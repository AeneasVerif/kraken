/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyRadialHelpers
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
# FrameCalc V2.10 Radial-Angle-Sorted `2k`-Sheet Pinch-Edge Twin Pairing WP Proofs (`27c`–`27e`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `27c`: `brep_vk_radial_cmp_wp`
* `27d`: `brep_vk_pair_pinch_edge_wp`
* `27e`: `brep_vk_pair_twins_radial_wp`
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

/-! ## 1. Local Stepping, Addressing, & Topology Helpers -/

private theorem rd_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem rd_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem rd_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem rd_sext32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (BitVec.signExtend 64 a, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm a, ())) k) m := h

private theorem rd_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem rd_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem rd_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem rd_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem rd_and_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a &&& b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.and i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem rd_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem rd_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

/-! ## 2. `27c`: `brep_vk_radial_cmp_wp` (Exact Deterministic CCW Comparator) -/

public theorem brep_vk_radial_cmp_wp (Γ : Env) :
    ∀ xs m Q X, brepVkRadialCmpSpec xs m Q X →
      Func.wp Γ brep_vk_radial_cmp.body xs m Q X := by
  dsimp only [brep_vk_radial_cmp]
  rintro ⟨bufsPtr, vaBv, h0Bv, haBv, hbBv, ecodeBv, ⟨⟩⟩ m Q X
    ⟨nv, np, nh, sP, fP, lP, hP,
     v00, lid0, fid0, sid0, p00, p01, p02,
     v0a, lida, fida, sida, pa0, pa1, pa2,
     v0b, lidb, fidb, sidb, pb0, pb1, pb2,
     _, _, _, _, ls, lf, ll, lh,
     lv0, llid0, lfid0, lsid0, lp00, lp01, lp02,
     lva, llida, lfida, lsida, lpa0, lpa1, lpa2,
     lvb, llidb, lfidb, lsidb, lpb0, lpb1, lpb2, hQ⟩
  let m0x := if v00 ≠ vaBv then 0#64 - p00 else p00
  let m0y := if v00 ≠ vaBv then 0#64 - p01 else p01
  let m0z := if v00 ≠ vaBv then 0#64 - p02 else p02
  let max := if v0a ≠ vaBv then 0#64 - pa0 else pa0
  let may := if v0a ≠ vaBv then 0#64 - pa1 else pa1
  let maz := if v0a ≠ vaBv then 0#64 - pa2 else pa2
  let mbx := if v0b ≠ vaBv then 0#64 - pb0 else pb0
  let mby := if v0b ≠ vaBv then 0#64 - pb1 else pb1
  let mbz := if v0b ≠ vaBv then 0#64 - pb2 else pb2
  change Q (vkPolyRadialCmpBv m0x m0y m0z max may maz mbx mby mbz ecodeBv, ()) m at hQ
  dsimp only [Func.wp, brep_vk_radial_cmp_body]
  -- Load M0
  apply rd_add_vi; apply vkPoly_wp_load64 lf
  apply rd_add_vi; apply vkPoly_wp_load64 ll
  apply rd_add_vi; apply vkPoly_wp_load64 lh
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 llid0
  apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lfid0
  apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lsid0
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lp00
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lp01
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lp02
  intro Jm0 ⟨hJm0, _⟩
  suffices hM0 : Jm0.1 (m0x, m0y, m0z, ()) m by
    apply rd_add_vi; apply vkPoly_wp_load64 lh
    apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lv0
    apply rd_cmp_vv_jnz
    · intro hNe
      have hNe' := vkPoly_ne_true hNe
      apply rd_sub_iv; apply rd_sub_iv; apply rd_sub_iv
      simpa [m0x, m0y, m0z, hNe'] using hM0
    · intro hEq
      have hEq' := vkPoly_ne_false hEq
      simpa [m0x, m0y, m0z, hEq'] using hM0
  apply hJm0; clear hJm0; dsimp only
  -- Load Ma
  apply rd_add_vi; apply vkPoly_wp_load64 lf
  apply rd_add_vi; apply vkPoly_wp_load64 ll
  apply rd_add_vi; apply vkPoly_wp_load64 lh
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 llida
  apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lfida
  apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lsida
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lpa0
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lpa1
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lpa2
  intro Jma ⟨hJma, _⟩
  suffices hMa : Jma.1 (max, may, maz, ()) m by
    apply rd_add_vi; apply vkPoly_wp_load64 lh
    apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lva
    apply rd_cmp_vv_jnz
    · intro hNe
      have hNe' := vkPoly_ne_true hNe
      apply rd_sub_iv; apply rd_sub_iv; apply rd_sub_iv
      simpa [max, may, maz, hNe'] using hMa
    · intro hEq
      have hEq' := vkPoly_ne_false hEq
      simpa [max, may, maz, hEq'] using hMa
  apply hJma; clear hJma; dsimp only
  -- Load Mb
  apply rd_add_vi; apply vkPoly_wp_load64 lf
  apply rd_add_vi; apply vkPoly_wp_load64 ll
  apply rd_add_vi; apply vkPoly_wp_load64 lh
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 llidb
  apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lfidb
  apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lsidb
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lpb0
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lpb1
  apply rd_add_vi; apply vkPoly_wp_load64 ls
  apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_load64 lpb2
  intro Jmb ⟨hJmb, _⟩
  suffices hMb : Jmb.1 (mbx, mby, mbz, ()) m by
    apply rd_add_vi; apply vkPoly_wp_load64 lh
    apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 lvb
    apply rd_cmp_vv_jnz
    · intro hNe
      have hNe' := vkPoly_ne_true hNe
      apply rd_sub_iv; apply rd_sub_iv; apply rd_sub_iv
      simpa [mbx, mby, mbz, hNe'] using hMb
    · intro hEq
      have hEq' := vkPoly_ne_false hEq
      simpa [mbx, mby, mbz, hEq'] using hMb
  apply hJmb; clear hJmb; dsimp only
  -- Compute exact `ca`, `da`, `half_a`
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h4N : (4 : BitVec 64).toNat = 4 := rfl
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  intro Jca ⟨hJca, _⟩
  suffices hCa : ∀ c : BitVec 64,
      c = (if ecodeBv.toNat < 2 then m0y * maz - m0z * may
           else if ecodeBv.toNat < 4 then m0z * max - m0x * maz else m0x * may - m0y * max) →
      Jca.1 (c, ()) m by
    apply rd_cmp_jnz
    · intro hc2; have h2 : ecodeBv.toNat < 2 := by have := vkPoly_ult_true hc2; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCa _ (by simp [h2])
    intro hcGe2; have hGe2 : ¬(ecodeBv.toNat < 2) := by have := vkPoly_ult_false hcGe2; omega
    intro Jca2 ⟨hJca2, _⟩
    have hCa2 : ∀ c,
        c = (if ecodeBv.toNat < 4 then m0z * max - m0x * maz else m0x * may - m0y * max) →
        Jca2.1 (c, ()) m := fun c hc => hJca2 (c, ()) m (hCa c (by simp [hGe2, hc]))
    apply rd_cmp_jnz
    · intro hc4; have h4 : ecodeBv.toNat < 4 := by have := vkPoly_ult_true hc4; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCa2 _ (by simp [h4])
    · intro hcGe4; have hGe4 : ¬(ecodeBv.toNat < 4) := by have := vkPoly_ult_false hcGe4; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCa2 _ (by simp [hGe4])
  intro ca hCaEq; apply hJca; clear hJca; dsimp only
  intro JcaS ⟨hJcaS, _⟩
  suffices hCaS : JcaS.1 (vkPolyRadialCrossBv m0x m0y m0z max may maz ecodeBv, ()) m by
    apply rd_and_vi; apply rd_cmp_jnz
    · intro hOdd; have hNe : (ecodeBv &&& 1#64) ≠ 0#64 := vkPoly_ne_true hOdd; apply rd_sub_iv
      unfold vkPolyRadialCrossBv at hCaS; dsimp only at hCaS
      rw [← hCaEq] at hCaS; simp only [hNe, ne_eq, not_false_eq_true, ↓reduceIte] at hCaS
      exact hCaS
    · intro hEv; have hEq : (ecodeBv &&& 1#64) = 0#64 := vkPoly_ne_false hEv
      unfold vkPolyRadialCrossBv at hCaS; dsimp only at hCaS
      rw [← hCaEq] at hCaS; simp only [hEq, ne_eq, not_true_eq_false, ↓reduceIte] at hCaS
      exact hCaS
  apply hJcaS; clear hJcaS; dsimp only
  apply rd_mul_vv; apply rd_mul_vv; apply rd_add_vv; apply rd_mul_vv; apply rd_add_vv
  intro Jha ⟨hJha, _⟩
  let ha := vkPolyRadialHalfBv m0x m0y m0z max may maz ecodeBv
  suffices hHa : Jha.1 (ha, ()) m by
    apply rd_cmp_jnz
    · intro hcPos; have hPos : 0 < (vkPolyRadialCrossBv m0x m0y m0z max may maz ecodeBv).toInt := by
        have := vkPoly_sgt_true hcPos; omega
      simp only [ha, vkPolyRadialHalfBv, hPos, true_or, ↓reduceIte] at hHa; exact hHa
    intro hcLe0
    have hLe0 : ¬(0 < (vkPolyRadialCrossBv m0x m0y m0z max may maz ecodeBv).toInt) := by
      have := vkPoly_sgt_false hcLe0; omega
    apply rd_cmp_jnz
    · intro hcZ; have hZ : vkPolyRadialCrossBv m0x m0y m0z max may maz ecodeBv = 0#64 :=
        vkPoly_eq_true hcZ
      constructor
      · intro hdPos; dsimp only [Arg.val] at hdPos
        have hDp : 0 < (m0x * max + m0y * may + m0z * maz).toInt := by
          have := vkPoly_sgt_true hdPos; omega
        simp only [ha, vkPolyRadialHalfBv, hZ, hDp, and_self, or_true, ↓reduceIte] at hHa; exact hHa
      · intro hdLe0; dsimp only [Arg.val] at hdLe0
        have hDl : ¬(0 < (m0x * max + m0y * may + m0z * maz).toInt) := by
          have := vkPoly_sgt_false hdLe0; omega
        simp only [ha, vkPolyRadialHalfBv, hLe0, hDl, and_false, or_self, ↓reduceIte] at hHa
        exact hHa
    · intro hcNz; have hNz : vkPolyRadialCrossBv m0x m0y m0z max may maz ecodeBv ≠ 0#64 :=
        vkPoly_eq_false hcNz
      simp only [ha, vkPolyRadialHalfBv, hLe0, hNz, false_and, or_self, ↓reduceIte] at hHa
      exact hHa
  apply hJha; clear hJha; dsimp only
  -- Compute exact `cb`, `db`, `half_b`
  intro Jcb ⟨hJcb, _⟩
  suffices hCb : ∀ c : BitVec 64,
      c = (if ecodeBv.toNat < 2 then m0y * mbz - m0z * mby
           else if ecodeBv.toNat < 4 then m0z * mbx - m0x * mbz else m0x * mby - m0y * mbx) →
      Jcb.1 (c, ()) m by
    apply rd_cmp_jnz
    · intro hc2; have h2 : ecodeBv.toNat < 2 := by have := vkPoly_ult_true hc2; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCb _ (by simp [h2])
    intro hcGe2; have hGe2 : ¬(ecodeBv.toNat < 2) := by have := vkPoly_ult_false hcGe2; omega
    intro Jcb2 ⟨hJcb2, _⟩
    have hCb2 : ∀ c,
        c = (if ecodeBv.toNat < 4 then m0z * mbx - m0x * mbz else m0x * mby - m0y * mbx) →
        Jcb2.1 (c, ()) m := fun c hc => hJcb2 (c, ()) m (hCb c (by simp [hGe2, hc]))
    apply rd_cmp_jnz
    · intro hc4; have h4 : ecodeBv.toNat < 4 := by have := vkPoly_ult_true hc4; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCb2 _ (by simp [h4])
    · intro hcGe4; have hGe4 : ¬(ecodeBv.toNat < 4) := by have := vkPoly_ult_false hcGe4; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCb2 _ (by simp [hGe4])
  intro cb hCbEq; apply hJcb; clear hJcb; dsimp only
  intro JcbS ⟨hJcbS, _⟩
  suffices hCbS : JcbS.1 (vkPolyRadialCrossBv m0x m0y m0z mbx mby mbz ecodeBv, ()) m by
    apply rd_and_vi; apply rd_cmp_jnz
    · intro hOdd; have hNe : (ecodeBv &&& 1#64) ≠ 0#64 := vkPoly_ne_true hOdd; apply rd_sub_iv
      unfold vkPolyRadialCrossBv at hCbS; dsimp only at hCbS
      rw [← hCbEq] at hCbS; simp only [hNe, ne_eq, not_false_eq_true, ↓reduceIte] at hCbS
      exact hCbS
    · intro hEv; have hEq : (ecodeBv &&& 1#64) = 0#64 := vkPoly_ne_false hEv
      unfold vkPolyRadialCrossBv at hCbS; dsimp only at hCbS
      rw [← hCbEq] at hCbS; simp only [hEq, ne_eq, not_true_eq_false, ↓reduceIte] at hCbS
      exact hCbS
  apply hJcbS; clear hJcbS; dsimp only
  apply rd_mul_vv; apply rd_mul_vv; apply rd_add_vv; apply rd_mul_vv; apply rd_add_vv
  intro Jhb ⟨hJhb, _⟩
  let hb := vkPolyRadialHalfBv m0x m0y m0z mbx mby mbz ecodeBv
  suffices hHb : Jhb.1 (hb, ()) m by
    apply rd_cmp_jnz
    · intro hcPos; have hPos : 0 < (vkPolyRadialCrossBv m0x m0y m0z mbx mby mbz ecodeBv).toInt := by
        have := vkPoly_sgt_true hcPos; omega
      simp only [hb, vkPolyRadialHalfBv, hPos, true_or, ↓reduceIte] at hHb; exact hHb
    intro hcLe0
    have hLe0 : ¬(0 < (vkPolyRadialCrossBv m0x m0y m0z mbx mby mbz ecodeBv).toInt) := by
      have := vkPoly_sgt_false hcLe0; omega
    apply rd_cmp_jnz
    · intro hcZ; have hZ : vkPolyRadialCrossBv m0x m0y m0z mbx mby mbz ecodeBv = 0#64 :=
        vkPoly_eq_true hcZ
      constructor
      · intro hdPos; dsimp only [Arg.val] at hdPos
        have hDp : 0 < (m0x * mbx + m0y * mby + m0z * mbz).toInt := by
          have := vkPoly_sgt_true hdPos; omega
        simp only [hb, vkPolyRadialHalfBv, hZ, hDp, and_self, or_true, ↓reduceIte] at hHb; exact hHb
      · intro hdLe0; dsimp only [Arg.val] at hdLe0
        have hDl : ¬(0 < (m0x * mbx + m0y * mby + m0z * mbz).toInt) := by
          have := vkPoly_sgt_false hdLe0; omega
        simp only [hb, vkPolyRadialHalfBv, hLe0, hDl, and_false, or_self, ↓reduceIte] at hHb
        exact hHb
    · intro hcNz; have hNz : vkPolyRadialCrossBv m0x m0y m0z mbx mby mbz ecodeBv ≠ 0#64 :=
        vkPoly_eq_false hcNz
      simp only [hb, vkPolyRadialHalfBv, hLe0, hNz, false_and, or_self, ↓reduceIte] at hHb
      exact hHb
  apply hJhb; clear hJhb; dsimp only
  -- Compare `ha` vs `hb`, then `cab`
  unfold vkPolyRadialCmpBv at hQ; dsimp only at hQ
  apply rd_cmp_vv_jnz
  · intro hLt; have hLtN : ha.toNat < hb.toNat := vkPoly_ult_true hLt
    dsimp only [ha, hb] at hLtN; simp only [hLtN, ↓reduceIte] at hQ; exact hQ
  intro hGe; have hGeN : ¬(ha.toNat < hb.toNat) := by have := vkPoly_ult_false hGe; omega
  dsimp only [ha, hb] at hGeN
  apply rd_cmp_vv_jnz
  · intro hGt; have hGtN : hb.toNat < ha.toNat := vkPoly_ugt_true hGt
    dsimp only [ha, hb] at hGtN; simp only [hGeN, hGtN, ↓reduceIte] at hQ; exact hQ
  intro hLe; have hLeN : ¬(hb.toNat < ha.toNat) := by have := vkPoly_ugt_false hLe; omega
  dsimp only [ha, hb] at hLeN
  intro Jcab ⟨hJcab, _⟩
  suffices hCab : ∀ c : BitVec 64,
      c = (if ecodeBv.toNat < 2 then may * mbz - maz * mby
           else if ecodeBv.toNat < 4 then maz * mbx - max * mbz else max * mby - may * mbx) →
      Jcab.1 (c, ()) m by
    apply rd_cmp_jnz
    · intro hc2; have h2 : ecodeBv.toNat < 2 := by have := vkPoly_ult_true hc2; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCab _ (by simp [h2])
    intro hcGe2; have hGe2 : ¬(ecodeBv.toNat < 2) := by have := vkPoly_ult_false hcGe2; omega
    intro Jcab2 ⟨hJcab2, _⟩
    have hCab2 : ∀ c,
        c = (if ecodeBv.toNat < 4 then maz * mbx - max * mbz else max * mby - may * mbx) →
        Jcab2.1 (c, ()) m := fun c hc => hJcab2 (c, ()) m (hCab c (by simp [hGe2, hc]))
    apply rd_cmp_jnz
    · intro hc4; have h4 : ecodeBv.toNat < 4 := by have := vkPoly_ult_true hc4; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCab2 _ (by simp [h4])
    · intro hcGe4; have hGe4 : ¬(ecodeBv.toNat < 4) := by have := vkPoly_ult_false hcGe4; omega
      apply rd_mul_vv; apply rd_mul_vv; apply rd_sub_vv; exact hCab2 _ (by simp [hGe4])
  intro cab hCabEq; apply hJcab; clear hJcab; dsimp only
  intro JcabS ⟨hJcabS, _⟩
  suffices hCabS : JcabS.1 (vkPolyRadialCrossBv max may maz mbx mby mbz ecodeBv, ()) m by
    apply rd_and_vi; apply rd_cmp_jnz
    · intro hOdd; have hNe : (ecodeBv &&& 1#64) ≠ 0#64 := vkPoly_ne_true hOdd; apply rd_sub_iv
      unfold vkPolyRadialCrossBv at hCabS; dsimp only at hCabS
      rw [← hCabEq] at hCabS; simp only [hNe, ne_eq, not_false_eq_true, ↓reduceIte] at hCabS
      exact hCabS
    · intro hEv; have hEq : (ecodeBv &&& 1#64) = 0#64 := vkPoly_ne_false hEv
      unfold vkPolyRadialCrossBv at hCabS; dsimp only at hCabS
      rw [← hCabEq] at hCabS; simp only [hEq, ne_eq, not_true_eq_false, ↓reduceIte] at hCabS
      exact hCabS
  apply hJcabS; clear hJcabS; dsimp only
  apply rd_cmp_jnz
  · intro hcPos; have hPos : 0 < (vkPolyRadialCrossBv max may maz mbx mby mbz ecodeBv).toInt := by
      have := vkPoly_sgt_true hcPos; omega
    simp only [hGeN, hLeN, hPos, ↓reduceIte] at hQ; exact hQ
  intro hcLe0; have hLe0 : ¬(0 < (vkPolyRadialCrossBv max may maz mbx mby mbz ecodeBv).toInt) := by
    have := vkPoly_sgt_false hcLe0; omega
  apply rd_cmp_jnz
  · intro hcNeg; have hNeg : (vkPolyRadialCrossBv max may maz mbx mby mbz ecodeBv).toInt < 0 := by
      have := vkPoly_slt_true hcNeg; omega
    simp only [hGeN, hLeN, hLe0, hNeg, ↓reduceIte] at hQ; exact hQ
  intro hcGe0; have hGe0 : ¬((vkPolyRadialCrossBv max may maz mbx mby mbz ecodeBv).toInt < 0) := by
    have := vkPoly_slt_false hcGe0; omega
  simp only [hGeN, hLeN, hLe0, hGe0, ↓reduceIte] at hQ; exact hQ

#assert_std3 brep_vk_radial_cmp_wp

/-! ## 3. `27d`: `brep_vk_pair_pinch_edge_wp` (Tier-1 Exact Perm/Sort/Alternation/Involution) -/

private theorem rd_wp_ecode_select {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {ex ey ez : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hK : wp Γ Q X (k (
      (if 0 < ex.toInt then 0#64
       else if ex.toInt < 0 then 1#64
       else if 0 < ey.toInt then 2#64
       else if ey.toInt < 0 then 3#64
       else if 0 < ez.toInt then 4#64
       else if ez.toInt < 0 then 5#64
       else 6#64), ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons (ts := [i64]) k Blocks.nil) fun Js0 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i64) (Arg.var ex, Arg.imm 0, ())) fun c0 =>
      Expr.jnz (Arg.var c0.fst) (Expr.jump Js0.fst (Arg.imm 0, ()))
        (Expr.group (fun _ => Blocks.cons (ts := [i64])
            (fun p => Expr.jump Js0.fst (Arg.var p.fst, ())) Blocks.nil) fun Js1 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.slt i64) (Arg.var ex, Arg.imm 0, ())) fun c1 =>
          Expr.jnz (Arg.var c1.fst) (Expr.jump Js1.fst (Arg.imm 1, ()))
            (Expr.group (fun _ => Blocks.cons (ts := [i64])
                (fun p => Expr.jump Js1.fst (Arg.var p.fst, ())) Blocks.nil) fun Js2 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i64) (Arg.var ey, Arg.imm 0, ())) fun c2 =>
              Expr.jnz (Arg.var c2.fst) (Expr.jump Js2.fst (Arg.imm 2, ()))
                (Expr.group (fun _ => Blocks.cons (ts := [i64])
                    (fun p => Expr.jump Js2.fst (Arg.var p.fst, ())) Blocks.nil) fun Js3 =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.slt i64) (Arg.var ey, Arg.imm 0, ())) fun c3 =>
                  Expr.jnz (Arg.var c3.fst) (Expr.jump Js3.fst (Arg.imm 3, ()))
                    (Expr.group (fun _ => Blocks.cons (ts := [i64])
                        (fun p => Expr.jump Js3.fst (Arg.var p.fst, ())) Blocks.nil) fun Js4 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i64)
                          (Arg.var ez, Arg.imm 0, ())) fun c4 =>
                      Expr.jnz (Arg.var c4.fst) (Expr.jump Js4.fst (Arg.imm 4, ()))
                        (Expr.group (fun _ => Blocks.cons (ts := [i64])
                            (fun p => Expr.jump Js4.fst (Arg.var p.fst, ())) Blocks.nil) fun Js5 =>
                          Expr.let_ (Op.mk (OpCode.cmp CmpOp.slt i64)
                              (Arg.var ez, Arg.imm 0, ())) fun c5 =>
                          Expr.jnz (Arg.var c5.fst) (Expr.jump Js5.fst (Arg.imm 5, ()))
                            (Expr.jump Js5.fst (Arg.imm 6, ())))))))) m := by
  have hZ : (0 : BitVec 64).toInt = 0 := rfl
  intro J0 ⟨hJ0, _⟩; apply rd_cmp_jnz
  · intro h; have hp : 0 < ex.toInt := by have := vkPoly_sgt_true h; omega
    exact hJ0 _ m (by simp only [hp, ↓reduceIte] at hK; exact hK)
  intro hf; have hp : ¬(0 < ex.toInt) := by have := vkPoly_sgt_false hf; omega
  simp only [hp, ↓reduceIte] at hK; intro J1 ⟨hJ1, _⟩; apply rd_cmp_jnz
  · intro h; have hn : ex.toInt < 0 := by have := vkPoly_slt_true h; omega
    exact hJ1 _ m (hJ0 _ m (by simp only [hn, ↓reduceIte] at hK; exact hK))
  intro hf; have hn : ¬(ex.toInt < 0) := by have := vkPoly_slt_false hf; omega
  simp only [hn, ↓reduceIte] at hK; intro J2 ⟨hJ2, _⟩; apply rd_cmp_jnz
  · intro h; have hp2 : 0 < ey.toInt := by have := vkPoly_sgt_true h; omega
    exact hJ2 _ m (hJ1 _ m (hJ0 _ m (by simp only [hp2, ↓reduceIte] at hK; exact hK)))
  intro hf; have hp2 : ¬(0 < ey.toInt) := by have := vkPoly_sgt_false hf; omega
  simp only [hp2, ↓reduceIte] at hK; intro J3 ⟨hJ3, _⟩; apply rd_cmp_jnz
  · intro h; have hn2 : ey.toInt < 0 := by have := vkPoly_slt_true h; omega
    exact hJ3 _ m (hJ2 _ m (hJ1 _ m (hJ0 _ m (by simp only [hn2, ↓reduceIte] at hK; exact hK))))
  intro hf; have hn2 : ¬(ey.toInt < 0) := by have := vkPoly_slt_false hf; omega
  simp only [hn2, ↓reduceIte] at hK; intro J4 ⟨hJ4, _⟩; apply rd_cmp_jnz
  · intro h; have hp3 : 0 < ez.toInt := by have := vkPoly_sgt_true h; omega
    exact hJ4 _ m (hJ3 _ m (hJ2 _ m (hJ1 _ m (hJ0 _ m
      (by simp only [hp3, ↓reduceIte] at hK; exact hK)))))
  intro hf; have hp3 : ¬(0 < ez.toInt) := by have := vkPoly_sgt_false hf; omega
  simp only [hp3, ↓reduceIte] at hK; intro J5 ⟨hJ5, _⟩; apply rd_cmp_jnz
  · intro h; have hn3 : ez.toInt < 0 := by have := vkPoly_slt_true h; omega
    exact hJ5 _ m (hJ4 _ m (hJ3 _ m (hJ2 _ m (hJ1 _ m (hJ0 _ m
      (by simp only [hn3, ↓reduceIte] at hK; exact hK))))))
  intro hf; have hn3 : ¬(ez.toInt < 0) := by have := vkPoly_slt_false hf; omega
  exact hJ5 _ m (hJ4 _ m (hJ3 _ m (hJ2 _ m (hJ1 _ m (hJ0 _ m
    (by simp only [hn3, ↓reduceIte] at hK; exact hK))))))

private theorem rd_radial_he_cmp_eq (vWs sWs fWs lWs heWs0 : List (BitVec 64))
    (vaBv vbBv h0 ha hb : BitVec 64) :
    let v00 := heWs0.getD (6 * h0.toNat) 0#64
    let s0 := (fWs.getD (4 * (lWs.getD (4 * (heWs0.getD (6 * h0.toNat + 5) 0#64).toNat) 0#64).toNat)
      0#64).toNat
    let v0a := heWs0.getD (6 * ha.toNat) 0#64
    let sa := (fWs.getD (4 * (lWs.getD (4 * (heWs0.getD (6 * ha.toNat + 5) 0#64).toNat) 0#64).toNat)
      0#64).toNat
    let v0b := heWs0.getD (6 * hb.toNat) 0#64
    let sb := (fWs.getD (4 * (lWs.getD (4 * (heWs0.getD (6 * hb.toNat + 5) 0#64).toNat) 0#64).toNat)
      0#64).toNat
    vkPolyRadialCmpBv
      (if v00 ≠ vaBv then 0#64 - sWs.getD (8 * s0 + 1) 0#64 else sWs.getD (8 * s0 + 1) 0#64)
      (if v00 ≠ vaBv then 0#64 - sWs.getD (8 * s0 + 2) 0#64 else sWs.getD (8 * s0 + 2) 0#64)
      (if v00 ≠ vaBv then 0#64 - sWs.getD (8 * s0 + 3) 0#64 else sWs.getD (8 * s0 + 3) 0#64)
      (if v0a ≠ vaBv then 0#64 - sWs.getD (8 * sa + 1) 0#64 else sWs.getD (8 * sa + 1) 0#64)
      (if v0a ≠ vaBv then 0#64 - sWs.getD (8 * sa + 2) 0#64 else sWs.getD (8 * sa + 2) 0#64)
      (if v0a ≠ vaBv then 0#64 - sWs.getD (8 * sa + 3) 0#64 else sWs.getD (8 * sa + 3) 0#64)
      (if v0b ≠ vaBv then 0#64 - sWs.getD (8 * sb + 1) 0#64 else sWs.getD (8 * sb + 1) 0#64)
      (if v0b ≠ vaBv then 0#64 - sWs.getD (8 * sb + 2) 0#64 else sWs.getD (8 * sb + 2) 0#64)
      (if v0b ≠ vaBv then 0#64 - sWs.getD (8 * sb + 3) 0#64 else sWs.getD (8 * sb + 3) 0#64)
      (vkPolyRadialEdgeCode vWs vaBv.toNat vbBv.toNat) =
    vkPolyRadialHeCmp vWs sWs fWs lWs heWs0 vaBv vbBv h0 ha hb := by
  unfold vkPolyRadialHeCmp vkPolyRadialHeVec
  by_cases h0f : heWs0.getD (6 * h0.toNat) 0#64 = vaBv <;>
    by_cases haf : heWs0.getD (6 * ha.toNat) 0#64 = vaBv <;>
    by_cases hbf : heWs0.getD (6 * hb.toNat) 0#64 = vaBv <;>
    simp only [h0f, haf, hbf, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]

private theorem rd_pinch_call_cmp {Γ : Env} {rs : List Ty} {Q' : Cont rs} {X' : XPost}
    {bufsPtr vPtr sPtr fPtr lPtr hPtr auxPtr vaBv vbBv h0 ha hb : BitVec 64}
    {vWs sWs fWs lWs auxW heWs0 : List (BitVec 64)} {nv np nh heCap : Nat} {mStat ml : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hCmp : Γ.Has "brep_vk_radial_cmp" brepVkRadialCmpSpec)
    (hNv56 : nv < 2 ^ 56) (hNp56 : np < 2 ^ 56) (hNhLeH : nh ≤ heCap) (hHe56 : heCap < 2 ^ 56)
    (hHeL0 : heWs0.length = 6 * heCap) (hH0Lt : h0.toNat < nh) (hha : ha.toNat < nh)
    (hhb : hb.toNat < nh)
    (lvP : loadVal mStat i64 bufsPtr = some vPtr)
    (lsP : loadVal mStat i64 (bufsPtr + 16#64) = some sPtr)
    (lfP : loadVal mStat i64 (bufsPtr + 32#64) = some fPtr)
    (llP : loadVal mStat i64 (bufsPtr + 48#64) = some lPtr)
    (lhP : loadVal mStat i64 (bufsPtr + 64#64) = some hPtr)
    (hGeom : VkPolyRadialGeomAt vPtr sPtr fPtr lPtr nv np vWs sWs fWs lWs mStat)
    (hTok0 : ∀ h, h < nh →
      let lid := (heWs0.getD (6 * h + 5) 0#64).toNat
      (heWs0.getD (6 * h) 0#64).toNat < nv ∧ (heWs0.getD (6 * h + 1) 0#64).toNat < nv ∧
      lid < np ∧ (lWs.getD (4 * lid) 0#64).toNat < np ∧
      (fWs.getD (4 * (lWs.getD (4 * lid) 0#64).toNat) 0#64).toNat < np)
    (hmC : (array64 auxPtr auxW ⋆ array64 hPtr heWs0 ⋆ Eq mStat) ml)
    (hk : wp Γ Q' X'
      (k (vkPolyRadialHeCmp vWs sWs fWs lWs heWs0 vaBv vbBv h0 ha hb, ())) ml) :
    wp Γ Q' X' (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vk_radial_cmp"
      (Arg.var bufsPtr, Arg.var vaBv, Arg.var h0, Arg.var ha, Arg.var hb,
       Arg.var (vkPolyRadialEdgeCode vWs vaBv.toNat vbBv.toNat), ()) k) ml := by
  have hmH : (array64 hPtr heWs0 ⋆ array64 auxPtr auxW ⋆ Eq mStat) ml := by fperm hmC
  have hmS : ((array64 auxPtr auxW ⋆ array64 hPtr heWs0) ⋆ Eq mStat) ml := by fperm hmC
  have hT := rd_geom_topo_at hNv56 hNp56 hNhLeH hHe56 hHeL0 lvP lsP lfP llP lhP hGeom hTok0 hmH
  have l0 := rd_geom_he_loads hHeL0 hNhLeH hH0Lt hGeom (hTok0 _ hH0Lt).2.2 hmH
  have la := rd_geom_he_loads hHeL0 hNhLeH hha hGeom (hTok0 _ hha).2.2 hmH
  have lb := rd_geom_he_loads hHeL0 hNhLeH hhb hGeom (hTok0 _ hhb).2.2 hmH
  apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val]
  refine ⟨nv, np, nh, sPtr, fPtr, lPtr, hPtr, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hH0Lt, hha, hhb, hT, vkPoly_load_eq hmS lsP, vkPoly_load_eq hmS lfP,
    vkPoly_load_eq hmS llP, vkPoly_load_eq hmS lhP,
    l0.1, l0.2.1, l0.2.2.1, l0.2.2.2.1, l0.2.2.2.2.1, l0.2.2.2.2.2.1, l0.2.2.2.2.2.2,
    la.1, la.2.1, la.2.2.1, la.2.2.2.1, la.2.2.2.2.1, la.2.2.2.2.2.1, la.2.2.2.2.2.2,
    lb.1, lb.2.1, lb.2.2.1, lb.2.2.2.1, lb.2.2.2.2.1, lb.2.2.2.2.2.1, lb.2.2.2.2.2.2, ?_⟩
  dsimp only; rw [rd_radial_he_cmp_eq vWs sWs fWs lWs heWs0 vaBv vbBv h0 ha hb]; exact hk

private theorem rd_load_aux_sext {auxPtr : BitVec 64} {auxWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (i : BitVec 32) (idx : Nat) (hiN : i.toNat = idx)
    (hi : idx < auxWs.length) (hSext : BitVec.signExtend 64 i = BitVec.ofNat 64 idx)
    (hm : (array64 auxPtr auxWs ⋆ R) m) :
    loadVal m i64 (auxPtr + (BitVec.signExtend 64 i) * 8) = some (auxWs.getD idx 0#64) := by
  rw [hSext, rd_mul_stride, show (8 : BitVec 64).toNat = 8 from rfl]
  have hN : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  rw [hN]; exact rd_load_arr idx hi hm

public theorem brep_vk_pair_pinch_edge_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vk_radial_cmp" brepVkRadialCmpSpec) :
    ∀ xs m Q X, brepVkPairPinchEdgeSpec xs m Q X →
      Func.wp Γ brep_vk_pair_pinch_edge.body xs m Q X := by
  dsimp only [brep_vk_pair_pinch_edge]
  rintro ⟨bufsPtr, workPtr, vaBv, vbBv, cntBv, ⟨⟩⟩ m Q X
    ⟨vPtr, sPtr, fPtr, lPtr, hPtr, auxPtr, vWs, sWs, fWs, lWs, auxWs0, heWs0,
     nv, np, nh, auxCap, heCap, R, hVaNe, hVaLt, hVbLt, hCntGe2, hCntLeA, hAux56,
     hNhLeH, hHe56, hNv56, hNp56, hAuxL0, hHeL0, hNd0, hInc0, hTok0, hm0, hRoR, hQ⟩
  obtain ⟨mAH, mStat, hu0, hd0, hmAH0, hRStat⟩ := sep_iff.mp (by fperm hm0 :
    ((array64 auxPtr auxWs0 ⋆ array64 hPtr heWs0) ⋆ R) m)
  rcases hRoR mStat hRStat with ⟨lAuxP, lvP, lsP, lfP, llP, lhP, hGeom⟩
  have hmSt0 : (array64 auxPtr auxWs0 ⋆ array64 hPtr heWs0 ⋆ Eq mStat) m := by
    have h := sep_iff.mpr ⟨mAH, mStat, hu0, hd0, hmAH0, rfl⟩; fperm h
  let h0 := auxWs0.getD 0 0#64
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have hH0Take : (auxWs0.take cntBv.toNat).getD 0 0#64 = h0 := rd_getD_take (by omega) (by omega)
  let ecRef := vkPolyRadialEdgeCode vWs vaBv.toNat vbBv.toNat
  let cmp := fun a b => vkPolyRadialHeCmp vWs sWs fWs lWs heWs0 vaBv vbBv h0 a b
  let Valid := VkPolyPinchEdgeValid vWs sWs fWs lWs heWs0 vaBv vbBv (auxWs0.take cntBv.toNat)
  have hRet3 : ∀ auxWs' ml', auxWs'.length = auxCap →
      (array64 auxPtr auxWs' ⋆ array64 hPtr heWs0 ⋆ Eq mStat) ml' → ¬Valid → Q (3#64, ()) ml' :=
    fun auxWs' ml' hAL' hm' hNot =>
      hQ 3#64 auxWs' heWs0 ml' (Or.inr rfl) hAL' hHeL0 (rd_he_pres_refl heWs0 nh) (fun _ _ _ => rfl)
        (by have h := vkPoly_sep_eq_weaken hRStat (by fperm hm' :
              ((array64 auxPtr auxWs' ⋆ array64 hPtr heWs0) ⋆ Eq mStat) ml'); fperm h)
        (fun h1 => absurd h1 (by decide)) (fun hV => absurd hV hNot)
  have lv := vkPoly_load_eq hmSt0 lvP; have hLdA := rd_geom_load_v hVaLt hGeom
  have hLdB := rd_geom_load_v hVbLt hGeom; dsimp only [Func.wp, brep_vk_pair_pinch_edge_body]
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdA.2.2.2)
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdB.2.2.2)
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdB.1); apply rd_mul_vv
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdA.1); apply rd_mul_vv; apply rd_sub_vv
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdB.2.1); apply rd_mul_vv
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdA.2.1); apply rd_mul_vv; apply rd_sub_vv
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdB.2.2.1); apply rd_mul_vv
  apply vkPoly_wp_load64 lv; apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 hLdA.2.2.1); apply rd_mul_vv; apply rd_sub_vv
  apply rd_wp_ecode_select; dsimp only; change wp Γ Q X _ m; apply rd_cmp_jnz
  · intro hc6; exact hRet3 auxWs0 m hAuxL0 hmSt0 (fun hV => hV.1 (vkPoly_eq_true hc6))
  intro hcNe6; have hEcNe6 : ecRef ≠ 6#64 := vkPoly_eq_false hcNe6
  apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lAuxP)
  apply rd_sext32; apply rd_mul_vi; apply rd_add_vv
  apply vkPoly_wp_load64 (rd_load_aux_sext 0#32 0 rfl (by omega) rfl
    (by fperm hmSt0 : (array64 auxPtr auxWs0 ⋆ (array64 hPtr heWs0 ⋆ Eq mStat)) m))
  have hH0Lt : h0.toNat < nh := (hInc0 0 (by omega)).1
  have hCallCmp : ∀ {rs : List Ty} {Q' : Cont rs} {X' : XPost} {auxW : List (BitVec 64)}
      {ml : Mem 64} {ha hb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs},
      ha.toNat < nh → hb.toNat < nh →
      (array64 auxPtr auxW ⋆ array64 hPtr heWs0 ⋆ Eq mStat) ml →
      wp Γ Q' X' (k (cmp ha hb, ())) ml →
      wp Γ Q' X' (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "brep_vk_radial_cmp"
        (Arg.var bufsPtr, Arg.var vaBv, Arg.var h0, Arg.var ha, Arg.var hb, Arg.var ecRef, ()) k)
        ml := fun hha hhb hmC hk =>
    rd_pinch_call_cmp hCmp hNv56 hNp56 hNhLeH hHe56 hHeL0 hH0Lt hha hhb
      lvP lsP lfP llP lhP hGeom hTok0 hmC hk
  -- Loop 1: Insertion sort `auxWs[1..cnt)` preserving `List.Perm`, `aux[0] = h0`, & sortedness
  floop_inv (inv := fun (si, ()) mlS => 1 ≤ si.toNat ∧ si.toNat ≤ cntBv.toNat ∧
      ∃ auxWsS : List (BitVec 64), auxWsS.length = auxCap ∧
        List.Perm (auxWsS.take cntBv.toNat) (auxWs0.take cntBv.toNat) ∧
        auxWsS.getD 0 0#64 = h0 ∧
        (Valid → ∀ a b, 1 ≤ a → a < b → b < si.toNat →
          (cmp (auxWsS.getD a 0#64) (auxWsS.getD b 0#64)).toInt < 0) ∧
        (array64 auxPtr auxWsS ⋆ array64 hPtr heWs0 ⋆ Eq mStat) mlS)
    (μ := fun (si, ()) => cntBv.toNat - si.toNat)
  · fjump; exact ⟨by omega, by omega, auxWs0, hAuxL0, List.Perm.refl _, rfl,
      fun _ _ _ _ _ h => by omega, hmSt0⟩
  rename_i mlS ihS hsiGe1 hsiLe auxWsS hAuxLS hPermS hH0S hSortS hmS
  apply rd_cmp_vv_jnz
  · intro hcSiLt
    have hsiLt : si.toNat < cntBv.toNat := vkPoly_ult_true hcSiLt
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lAuxP)
    apply rd_mul_vi; apply rd_add_vv
    apply vkPoly_wp_load64 (rd_load_stride8 (idx := si) (by omega) (by fperm hmS :
      (array64 auxPtr auxWsS ⋆ (array64 hPtr heWs0 ⋆ Eq mStat)) mlS))
    let key := auxWsS.getD si.toNat 0#64
    have hKeyLt : key.toNat < nh := by
      rcases rd_perm_mem_exists hPermS (by omega) (by omega) hsiLt with ⟨j, hj, hEq⟩
      dsimp only [key]; rw [← hEq]; exact (hInc0 j hj).1
    floop_inv (inv := fun (pos, mv, ()) mlI => 1 ≤ pos.toNat ∧ pos.toNat ≤ si.toNat ∧
        ∃ auxWsI : List (BitVec 64), auxWsI.length = auxCap ∧
          List.Perm ((auxWsI.set pos.toNat key).take cntBv.toNat) (auxWs0.take cntBv.toNat) ∧
          (auxWsI.set pos.toNat key).getD 0 0#64 = h0 ∧
          (Valid →
            (∀ a b, 1 ≤ a → a < b → b ≤ si.toNat → a ≠ pos.toNat → b ≠ pos.toNat →
              (cmp (auxWsI.getD a 0#64) (auxWsI.getD b 0#64)).toInt < 0) ∧
            (∀ b, pos.toNat < b → b ≤ si.toNat → (cmp key (auxWsI.getD b 0#64)).toInt < 0) ∧
            (mv = 0#64 → 1 < pos.toNat →
              0 < (cmp key (auxWsI.getD (pos.toNat - 1) 0#64)).toInt)) ∧
          (array64 auxPtr auxWsI ⋆ array64 hPtr heWs0 ⋆ Eq mStat) mlI)
      (μ := fun (pos, mv, ()) => pos.toNat + (if mv = 0#64 then 0 else 1))
    · fjump
      refine ⟨hsiGe1, Nat.le_refl _, auxWsS, hAuxLS,
        by rw [rd_set_self_getD (by omega)]; exact hPermS,
        by rw [rd_set_self_getD (by omega)]; exact hH0S,
        fun hV => ⟨fun a b ha1 hab hbsi _ hbNe => hSortS hV a b ha1 hab (by omega),
          fun b h1 h2 => by omega, fun h0 => absurd h0 (by decide)⟩, hmS⟩
    rename_i mlI ihI hposGe1 hposLe auxWsI hAuxLI hPermI hH0I hSortI hmI
    intro JexI ⟨hJexI, _⟩
    suffices hExitI : (pos.toNat = 1 ∨ mv = 0#64) → JexI.1 () mlI by
      apply rd_cmp_jnz
      · intro hcPosGt1
        have hposGt1 : 1 < pos.toNat := by have := vkPoly_ugt_true hcPosGt1; simpa using this
        apply rd_cmp_jnz
        · intro hcMvNz
          have hmvNz : mv ≠ 0#64 := vkPoly_ne_true hcMvNz
          have hSubP : (pos - 1).toNat = pos.toNat - 1 :=
            vkPoly_bv64_sub_toNat (by show 1 ≤ pos.toNat; omega)
          apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lAuxP)
          apply rd_sub_vi; apply rd_mul_vi; apply rd_add_vv
          apply vkPoly_wp_load64 (rd_load_stride8 (idx := pos - 1) (by rw [hSubP]; omega)
            (by fperm hmI : (array64 auxPtr auxWsI ⋆ (array64 hPtr heWs0 ⋆ Eq mStat)) mlI))
          let pv := auxWsI.getD (pos - 1).toNat 0#64
          have hPvEq : pv = (auxWsI.set pos.toNat key).getD (pos.toNat - 1) 0#64 := by
            dsimp only [pv]; rw [hSubP, vkPoly_getD_set_ne auxWsI (by omega) key]
          have hKeyEq : key = (auxWsI.set pos.toNat key).getD pos.toNat 0#64 :=
            (vkPoly_getD_set_self auxWsI (by omega) key).symm
          have hSetL : (auxWsI.set pos.toNat key).length = auxCap := by simp [hAuxLI]
          have hPvLt : pv.toNat < nh := by
            rcases rd_perm_mem_exists hPermI (by omega) (by omega)
              (k := pos.toNat - 1) (by omega) with ⟨j, hj, hEq⟩
            rw [hPvEq, ← hEq]; exact (hInc0 j hj).1
          apply hCallCmp hKeyLt hPvLt hmI; apply rd_cmp_jnz
          · intro hcZ; dsimp only at hcZ
            refine hRet3 auxWsI mlI hAuxLI hmI (fun hV => ?_)
            have hKeyNePv : key ≠ pv := fun heq => by
              have := rd_perm_nodup_inj hPermI hNd0 (by omega) pos.toNat (pos.toNat - 1)
                (by omega) (by omega) (by rw [← hKeyEq, ← hPvEq, heq])
              omega
            have hMemK : key ∈ auxWs0.take cntBv.toNat := hPermI.subset (by
              have h := rd_mem_take_of_lt (xs := auxWsI.set pos.toNat key) (n := cntBv.toNat)
                (i := pos.toNat) (by omega) (by omega); rwa [← hKeyEq] at h)
            have hMemP : pv ∈ auxWs0.take cntBv.toNat := hPermI.subset (by
              have h := rd_mem_take_of_lt (xs := auxWsI.set pos.toNat key) (n := cntBv.toNat)
                (i := pos.toNat - 1) (by omega) (by omega); rwa [← hPvEq] at h)
            have h0c : (cmp key pv).toInt = 0 := by rw [vkPoly_eq_true hcZ]; rfl
            have hNe := hV.2.2.1 key hMemK pv hMemP hKeyNePv
            dsimp only at hNe; rw [hH0Take] at hNe; exact hNe h0c
          intro hcNeZ; dsimp only at hcNeZ; intro Jmv ⟨hJmv, _⟩; apply rd_cmp_jnz
          · intro hcLt; dsimp only at hcLt
            have hCmpLt : (cmp key pv).toInt < 0 := by have := vkPoly_slt_true hcLt; omega
            have ⟨hStPv, hmI1⟩ := vkPoly_stFlat pos pv (by omega)
              (by fperm hmI : (array64 auxPtr auxWsI ⋆ (array64 hPtr heWs0 ⋆ Eq mStat)) mlI)
            apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lAuxP)
            apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_store64 hStPv
            apply rd_sub_vi; apply hJmv _ _
            have hSw := rd_perm_take_set_swap (xs := auxWsI) (cnt := cntBv.toNat)
              (pos := pos.toNat) (key := key) hposGe1 (by omega) (by omega)
            have hPvSub : auxWsI.getD (pos.toNat - 1) 0#64 = pv := by dsimp only [pv]; rw [hSubP]
            refine ihI (pos - 1, mv, ()) _ (by dsimp only; rw [hSubP]; omega)
              ⟨by rw [hSubP]; omega, by rw [hSubP]; omega, auxWsI.set pos.toNat pv,
               by simp [hAuxLI], by rw [hSubP, ← hPvSub]; exact hSw.trans hPermI,
               by rw [hSubP, vkPoly_getD_set_ne (auxWsI.set pos.toNat pv) (by omega) key,
                      vkPoly_getD_set_ne auxWsI (by omega) pv,
                      ← vkPoly_getD_set_ne (i := pos.toNat) (j := 0) auxWsI (by omega) key]
                  exact hH0I,
               fun hV => ?_, by fperm hmI1⟩
            have ⟨hS1, hS2⟩ := rd_ins_shift_sorted (cmp := cmp) hposGt1 hposLe (by omega)
              (hSortI hV).1 (hSortI hV).2.1 (by rwa [hPvSub])
            rw [hSubP, ← hPvSub]; exact ⟨hS1, hS2, fun h0 => absurd h0 hmvNz⟩
          · intro hcGe; dsimp only at hcGe
            have hCmpGt : 0 < (cmp key pv).toInt := by
              have hge : ¬((cmp key pv).toInt < 0) := by have := vkPoly_slt_false hcGe; omega
              have hnz : (cmp key pv).toInt ≠ 0 :=
                fun h => vkPoly_eq_false hcNeZ (BitVec.eq_of_toInt_eq h)
              omega
            apply hJmv _ _
            exact ihI (pos, 0#64, ()) mlI (by dsimp only; simp [hmvNz])
              ⟨hposGe1, hposLe, auxWsI, hAuxLI, hPermI, hH0I,
               fun hV => ⟨(hSortI hV).1, (hSortI hV).2.1, fun _ _ => by rwa [← hSubP]⟩, hmI⟩
        · intro hcMvZ; exact hExitI (Or.inr (vkPoly_ne_false hcMvZ))
      · intro hcPosLe1; dsimp only at hcPosLe1
        exact hExitI (Or.inl (by have := vkPoly_ugt_false hcPosLe1; omega))
    intro hDoneI; apply hJexI; clear hJexI; dsimp only
    have ⟨hStK, hmS1⟩ := vkPoly_stFlat pos key (by omega)
      (by fperm hmI : (array64 auxPtr auxWsI ⋆ (array64 hPtr heWs0 ⋆ Eq mStat)) mlI)
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lAuxP); apply rd_mul_vi
    apply rd_add_vv; apply vkPoly_wp_store64 hStK; apply rd_add_vi
    have hIncS := vkPoly_bv64_add1_toNat (x := si) (by omega)
    refine ihS (si + 1, ()) _ (rd_inc_dec hsiLt (by omega))
      ⟨by rw [hIncS]; omega, rd_inc_le hsiLt (by omega), auxWsI.set pos.toNat key, by simp [hAuxLI],
       hPermI, hH0I, fun hV => ?_, by fperm hmS1⟩
    rw [hIncS]; exact rd_ins_place_sorted hposGe1 hposLe hsiLt (by omega)
      (fun a b ha hb => by
        have h := hV.2.2.2.1 a (hPermI.subset ha) b (hPermI.subset hb)
        dsimp only at h; rwa [hH0Take] at h)
      (fun a b c ha hb hc => by
        have h := hV.2.2.2.2.1 a (hPermI.subset ha) b (hPermI.subset hb) c (hPermI.subset hc)
        dsimp only at h; rwa [hH0Take] at h)
      (hSortI hV).1 (hSortI hV).2.1
      (fun hGt1 => (hSortI hV).2.2 (hDoneI.elim (fun h1 => absurd h1 (by omega)) id) hGt1)
  -- Loop 2: strict increasing radial order check `k = 0..cnt-2`
  intro hcSiGe; dsimp only at hcSiGe
  have hSiEq : si.toNat = cntBv.toNat := by have := vkPoly_ult_false hcSiGe; omega
  have hIncS : ∀ k, k < cntBv.toNat →
      let h := (auxWsS.getD k 0#64).toNat
      h < nh ∧ ((heWs0.getD (6 * h) 0#64 = vaBv ∧ heWs0.getD (6 * h + 1) 0#64 = vbBv) ∨
        (heWs0.getD (6 * h) 0#64 = vbBv ∧ heWs0.getD (6 * h + 1) 0#64 = vaBv)) := fun k hk => by
    rcases rd_perm_mem_exists hPermS (by omega) (by omega) hk with ⟨j, hj, hEq⟩
    dsimp only; rw [← hEq]; exact hInc0 j hj
  floop_inv (inv := fun (k, ()) mlC => mlS = mlC ∧ k.toNat ≤ cntBv.toNat ∧
      ∀ j, j < k.toNat → j + 1 < cntBv.toNat →
        (cmp (auxWsS.getD j 0#64) (auxWsS.getD (j + 1) 0#64)).toInt < 0)
    (μ := fun (k, ()) => cntBv.toNat - k.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ihC hkCLe hOrdC
  apply rd_add_vi; apply rd_cmp_vv_jnz
  · intro hcK1Lt
    have hk1Lt : (k + 1).toNat < cntBv.toNat := vkPoly_ult_true hcK1Lt
    have hIncK : (k + 1).toNat = k.toNat + 1 := vkPoly_bv64_add1_toNat (x := k) (by omega)
    have hkLt : k.toNat < cntBv.toNat := by omega
    have hmAuxS : (array64 auxPtr auxWsS ⋆ (array64 hPtr heWs0 ⋆ Eq mStat)) mlS := by fperm hmS
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lAuxP); apply rd_mul_vi
    apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_stride8 (idx := k) (by omega) hmAuxS)
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lAuxP); apply rd_add_vi
    apply rd_mul_vi; apply rd_add_vv
    apply vkPoly_wp_load64 (rd_load_stride8 (idx := k + 1) (by omega) hmAuxS)
    apply hCallCmp (hIncS k.toNat hkLt).1 (hIncS (k + 1).toNat hk1Lt).1 hmS; apply rd_cmp_jnz
    · intro hcGe; dsimp only at hcGe
      refine hRet3 auxWsS mlS hAuxLS hmS (fun hV => ?_)
      have hge : 0 ≤ (cmp (auxWsS.getD k.toNat 0#64) (auxWsS.getD (k + 1).toNat 0#64)).toInt := by
        have := vkPoly_sge_true hcGe; omega
      by_cases hk0 : k.toNat = 0
      · have hNe : auxWsS.getD (k + 1).toNat 0#64 ≠ h0 := fun heq => by
          have := rd_perm_nodup_inj hPermS hNd0 (by omega) (k + 1).toNat 0 hk1Lt (by omega)
            (by rw [heq, hH0S])
          omega
        have hlt := hV.2.1 _ (hPermS.subset (rd_mem_take_of_lt hk1Lt (by omega)))
          (by rw [hH0Take]; exact hNe)
        dsimp only at hlt; rw [hH0Take] at hlt; dsimp only [cmp] at hge
        rw [hk0, hH0S] at hge; omega
      · have hlt := hSortS hV k.toNat (k + 1).toNat (by omega) (by omega) (by omega); omega
    intro hcLt; dsimp only at hcLt
    have hlt : (cmp (auxWsS.getD k.toNat 0#64) (auxWsS.getD (k + 1).toNat 0#64)).toInt < 0 := by
      have := vkPoly_sge_false hcLt; omega
    apply rd_add_vi
    refine ihC (k + 1, ()) mlS (rd_inc_dec hkLt (by omega)) ⟨rfl, rd_inc_le hkLt (by omega), ?_⟩
    intro j hj1 hj2; rw [hIncK] at hj1
    by_cases heq : j = k.toNat; · subst heq; rw [← hIncK]; exact hlt
    exact hOrdC j (by omega) hj2
  intro hcKGe
  have hOrdAll : ∀ j, j + 1 < cntBv.toNat →
      (cmp (auxWsS.getD j 0#64) (auxWsS.getD (j + 1) 0#64)).toInt < 0 := fun j hj => by
    dsimp only at hcKGe
    have hkGe : cntBv.toNat ≤ (k + 1).toNat := by have := vkPoly_ult_false hcKGe; omega
    have hIncK : (k + 1).toNat = k.toNat + 1 := vkPoly_bv64_add1_toNat (x := k) (by omega)
    exact hOrdC j (by omega) hj
  floop_inv (inv := fun (kA, ()) mlA => mlS = mlA ∧ kA.toNat ≤ cntBv.toNat ∧
      ∀ j, j < kA.toNat →
        let jn := if j + 1 = cntBv.toNat then 0 else j + 1
        (heWs0.getD (6 * (auxWsS.getD j 0#64).toNat) 0#64 = vaBv) ≠
          (heWs0.getD (6 * (auxWsS.getD jn 0#64).toNat) 0#64 = vaBv))
    (μ := fun (kA, ()) => cntBv.toNat - kA.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ihA hkALe hAltA
  apply rd_cmp_vv_jnz
  · intro hcKALt
    have hkALt : kA.toNat < cntBv.toNat := vkPoly_ult_true hcKALt
    apply rd_add_vi; intro Jkn ⟨hJkn, _⟩
    suffices hKn : ∀ kn : BitVec 64,
        kn.toNat = (if kA.toNat + 1 = cntBv.toNat then 0 else kA.toNat + 1) → Jkn.1 (kn, ()) mlS by
      have hIncA := vkPoly_bv64_add1_toNat (x := kA) (by omega)
      apply rd_cmp_vv_jnz
      · intro hcEq; dsimp only at hcEq; have hEq : kA.toNat + 1 = cntBv.toNat := by
          have := congrArg BitVec.toNat (vkPoly_eq_true hcEq); omega
        exact hKn 0#64 (by simp only [hEq, ↓reduceIte]; rfl)
      · intro hcNe; dsimp only at hcNe; have hNe : kA.toNat + 1 ≠ cntBv.toNat := fun h =>
          vkPoly_eq_false hcNe (BitVec.eq_of_toNat_eq (by omega))
        exact hKn (kA + 1) (by simp only [hNe, ↓reduceIte, hIncA])
    intro kn hknEq; apply hJkn; clear hJkn; dsimp only
    have hknLt : kn.toNat < cntBv.toNat := by rw [hknEq]; split <;> omega
    have hmAuxS : (array64 auxPtr auxWsS ⋆ (array64 hPtr heWs0 ⋆ Eq mStat)) mlS := by fperm hmS
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lAuxP); apply rd_mul_vi
    apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_stride8 (idx := kA) (by omega) hmAuxS)
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lAuxP); apply rd_mul_vi
    apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_stride8 (idx := kn) (by omega) hmAuxS)
    have hHkLt := (hIncS kA.toNat hkALt).1; have hHknLt := (hIncS kn.toNat hknLt).1
    have hmHeS : (array64 hPtr heWs0 ⋆ (array64 auxPtr auxWsS ⋆ Eq mStat)) mlS := by fperm hmS
    intro Jfk ⟨hJfk, _⟩
    suffices hFk : ∀ fk : BitVec 64,
        (fk = 1#64 ↔ heWs0.getD (6 * (auxWsS.getD kA.toNat 0#64).toNat) 0#64 = vaBv) ∧
        (fk = 0#64 ∨ fk = 1#64) → Jfk.1 (fk, ()) mlS by
      apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lhP); apply rd_mul_vi
      apply rd_add_vv
      apply vkPoly_wp_load64 (rd_load_he0 (auxWsS.getD kA.toNat 0#64) (by omega) hmHeS)
      exact ⟨fun h => hFk 1#64 ⟨⟨fun _ => vkPoly_eq_true h, fun _ => rfl⟩, Or.inr rfl⟩,
        fun h => hFk 0#64 ⟨⟨fun h1 => absurd h1 (by decide),
          fun he => absurd he (vkPoly_eq_false h)⟩, Or.inl rfl⟩⟩
    intro fk ⟨hFkIff, hFk01⟩; apply hJfk; clear hJfk; dsimp only
    intro Jfkn ⟨hJfkn, _⟩
    suffices hFkn : ∀ fkn : BitVec 64,
        (fkn = 1#64 ↔ heWs0.getD (6 * (auxWsS.getD kn.toNat 0#64).toNat) 0#64 = vaBv) ∧
        (fkn = 0#64 ∨ fkn = 1#64) → Jfkn.1 (fkn, ()) mlS by
      apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmS lhP); apply rd_mul_vi
      apply rd_add_vv
      apply vkPoly_wp_load64 (rd_load_he0 (auxWsS.getD kn.toNat 0#64) (by omega) hmHeS)
      exact ⟨fun h => hFkn 1#64 ⟨⟨fun _ => vkPoly_eq_true h, fun _ => rfl⟩, Or.inr rfl⟩,
        fun h => hFkn 0#64 ⟨⟨fun h1 => absurd h1 (by decide),
          fun he => absurd he (vkPoly_eq_false h)⟩, Or.inl rfl⟩⟩
    intro fkn ⟨hFknIff, hFkn01⟩; apply hJfkn; clear hJfkn; dsimp only
    apply rd_cmp_vv_jnz
    · intro hcEq
      refine hRet3 auxWsS mlS hAuxLS hmS (fun hV => ?_)
      have hLenT : (auxWsS.take cntBv.toNat).length = cntBv.toNat := by simp; omega
      have hAltV := hV.2.2.2.2.2 (auxWsS.take cntBv.toNat) hPermS
        (by rw [rd_getD_take (by omega) (by omega), hH0Take]; exact hH0S)
        (fun j hj => by
          rw [hLenT] at hj
          rw [rd_getD_take (xs := auxWsS) (by omega) (by omega),
              rd_getD_take (xs := auxWsS) hj (by omega), hH0Take]
          exact hOrdAll j hj) kA.toNat (by omega)
      dsimp only at hAltV; rw [hLenT] at hAltV
      rw [rd_getD_take (xs := auxWsS) hkALt (by omega),
          rd_getD_take (xs := auxWsS) (by split <;> omega) (by omega), ← hknEq] at hAltV
      have hEqF := vkPoly_eq_true hcEq
      exact hAltV (propext ⟨fun h => hFknIff.mp (hEqF ▸ hFkIff.mpr h),
        fun h => hFkIff.mp (hEqF.symm ▸ hFknIff.mpr h)⟩)
    intro hcNe
    have hNeP : (heWs0.getD (6 * (auxWsS.getD kA.toNat 0#64).toNat) 0#64 = vaBv) ≠
        (heWs0.getD (6 * (auxWsS.getD kn.toNat 0#64).toNat) 0#64 = vaBv) := fun hEqP => by
      have hNeF := vkPoly_eq_false hcNe
      rcases hFk01 with rfl | rfl <;> rcases hFkn01 with rfl | rfl
      · exact hNeF rfl
      · exact absurd (hFkIff.mpr (hEqP.mpr (hFknIff.mp rfl))) (by decide)
      · exact absurd (hFknIff.mpr (hEqP.mp (hFkIff.mp rfl))) (by decide)
      · exact hNeF rfl
    apply rd_add_vi; have hIncA := vkPoly_bv64_add1_toNat (x := kA) (by omega)
    refine ihA (kA + 1, ()) mlS (rd_inc_dec hkALt (by omega)) ⟨rfl, rd_inc_le hkALt (by omega), ?_⟩
    intro j hj; rw [hIncA] at hj
    by_cases heq : j = kA.toNat; · subst heq; rw [← hknEq]; exact hNeP
    exact hAltA j (by omega)
  -- Loop 4: pair every BWD sheet with its CCW-next FWD sheet
  intro hcAGe; dsimp only at hcAGe
  have hAltAll : ∀ j, j < cntBv.toNat →
      let jn := if j + 1 = cntBv.toNat then 0 else j + 1
      (heWs0.getD (6 * (auxWsS.getD j 0#64).toNat) 0#64 = vaBv) ≠
        (heWs0.getD (6 * (auxWsS.getD jn 0#64).toNat) 0#64 = vaBv) :=
    fun j hj => hAltA j (by have := vkPoly_ult_false hcAGe; omega)
  floop_inv (inv := fun (kP, ()) mlP => kP.toNat ≤ cntBv.toNat ∧
      ∃ heWsP : List (BitVec 64), heWsP.length = 6 * heCap ∧
        VkPolyHeNonTwinPreserved heWs0 heWsP nh ∧
        (∀ h, h < nh → (∀ j, j < cntBv.toNat → (auxWs0.getD j 0#64).toNat ≠ h) →
          heWsP.getD (6 * h + 2) 0#64 = heWs0.getD (6 * h + 2) 0#64) ∧
        (∀ j, j < kP.toNat →
          let jn := if j + 1 = cntBv.toNat then 0 else j + 1
          let hj := auxWsS.getD j 0#64; let hjn := auxWsS.getD jn 0#64
          heWs0.getD (6 * hj.toNat) 0#64 ≠ vaBv →
            heWsP.getD (6 * hj.toNat + 2) 0#64 = hjn ∧
            heWsP.getD (6 * hjn.toNat + 2) 0#64 = hj) ∧
        (array64 auxPtr auxWsS ⋆ array64 hPtr heWsP ⋆ Eq mStat) mlP)
    (μ := fun (kP, ()) => cntBv.toNat - kP.toNat)
  · fjump; exact ⟨Nat.zero_le _, heWs0, hHeL0, rd_he_pres_refl heWs0 nh, fun _ _ _ => rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), hmS⟩
  rename_i mlP ihP hkPLe heWsP hHeLP hPresP hNonIncP hPairP hmP
  apply rd_cmp_vv_jnz
  · intro hcKPLt
    have hkPLt : kP.toNat < cntBv.toNat := vkPoly_ult_true hcKPLt
    apply rd_add_vi; intro Jkn ⟨hJkn, _⟩
    suffices hKn : ∀ kn : BitVec 64,
        kn.toNat = (if kP.toNat + 1 = cntBv.toNat then 0 else kP.toNat + 1) → Jkn.1 (kn, ()) mlP by
      have hIncP := vkPoly_bv64_add1_toNat (x := kP) (by omega)
      apply rd_cmp_vv_jnz
      · intro hcEq; dsimp only at hcEq; have hEq : kP.toNat + 1 = cntBv.toNat := by
          have := congrArg BitVec.toNat (vkPoly_eq_true hcEq); omega
        exact hKn 0#64 (by simp only [hEq, ↓reduceIte]; rfl)
      · intro hcNe; dsimp only at hcNe; have hNe : kP.toNat + 1 ≠ cntBv.toNat := fun h =>
          vkPoly_eq_false hcNe (BitVec.eq_of_toNat_eq (by omega))
        exact hKn (kP + 1) (by simp only [hNe, ↓reduceIte, hIncP])
    intro kn hknEq; apply hJkn; clear hJkn; dsimp only
    have hknLt : kn.toNat < cntBv.toNat := by rw [hknEq]; split <;> omega
    have hmAuxP : (array64 auxPtr auxWsS ⋆ (array64 hPtr heWsP ⋆ Eq mStat)) mlP := by fperm hmP
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lAuxP); apply rd_mul_vi
    apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_stride8 (idx := kP) (by omega) hmAuxP)
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lAuxP); apply rd_mul_vi
    apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_stride8 (idx := kn) (by omega) hmAuxP)
    let hk := auxWsS.getD kP.toNat 0#64; let hkn := auxWsS.getD kn.toNat 0#64
    have hHkLt : hk.toNat < nh := (hIncS kP.toNat hkPLt).1
    have hHknLt : hkn.toNat < nh := (hIncS kn.toNat hknLt).1
    have hmHeP : (array64 hPtr heWsP ⋆ (array64 auxPtr auxWsS ⋆ Eq mStat)) mlP := by fperm hmP
    have hV0Eq := rd_he_pres_v0 hPresP (by omega : 6 * hk.toNat < heWs0.length)
    intro Jp ⟨hJp, _⟩
    suffices hNextP : ∀ heWs' ml', heWs'.length = 6 * heCap →
        VkPolyHeNonTwinPreserved heWs0 heWs' nh →
        (∀ h, h < nh → (∀ j, j < cntBv.toNat → (auxWs0.getD j 0#64).toNat ≠ h) →
          heWs'.getD (6 * h + 2) 0#64 = heWs0.getD (6 * h + 2) 0#64) →
        (∀ j, j < kP.toNat + 1 →
          let jn := if j + 1 = cntBv.toNat then 0 else j + 1
          let hj := auxWsS.getD j 0#64; let hjn := auxWsS.getD jn 0#64
          heWs0.getD (6 * hj.toNat) 0#64 ≠ vaBv →
            heWs'.getD (6 * hj.toNat + 2) 0#64 = hjn ∧
            heWs'.getD (6 * hjn.toNat + 2) 0#64 = hj) →
        (array64 auxPtr auxWsS ⋆ array64 hPtr heWs' ⋆ Eq mStat) ml' → Jp.1 () ml' by
      apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lhP)
      apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_he0 hk (by omega) hmHeP)
      apply rd_cmp_vv_jnz
      · intro hcBwd
        have hBwd : heWs0.getD (6 * hk.toNat) 0#64 ≠ vaBv := by
          rw [← hV0Eq]; exact vkPoly_ne_true hcBwd
        have ⟨hSt1, hm1⟩ := vkPoly_stOff hk 6 2 hkn (by decide) (by omega) hmHeP
        have ⟨hSt2, hm2⟩ := vkPoly_stOff hkn 6 2 hk (by decide) (by simp [hHeLP]; omega) hm1
        apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmP lhP); apply rd_mul_vi
        apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_store64 hSt1
        apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq (by fperm hm1) lhP); apply rd_mul_vi
        apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_store64 hSt2
        have hPr' := rd_he_pres_trans (by omega) hPresP
          (rd_he_pres_trans (by simp) (rd_he_set_twin_nonTwin hkn hHkLt)
            (rd_he_set_twin_nonTwin hk hHknLt))
        have hNI1 := rd_pinch_noninc_set hPermS (by omega) (by omega) hkPLt hNonIncP (val := hkn)
        have hNI2 := rd_pinch_noninc_set hPermS (by omega) (by omega) hknLt hNI1 (val := hk)
        have hStep := rd_pinch_bwd_pair_step hCntGe2 (by omega) hkPLt (by omega)
          (hPermS.nodup_iff.mpr hNd0) (fun k' hk' => (hIncS k' hk').1) hAltAll hBwd hPairP
        dsimp only at hStep; rw [← hknEq] at hStep
        exact hNextP _ _ (by simp [hHeLP]) hPr' hNI2 hStep (by fperm hm2)
      · intro hcFwd
        have hFwd : heWs0.getD (6 * hk.toNat) 0#64 = vaBv := by
          rw [← hV0Eq]; exact vkPoly_ne_false hcFwd
        refine hNextP heWsP mlP hHeLP hPresP hNonIncP (fun j hj => ?_) hmP
        by_cases heq : j = kP.toNat; · dsimp only; rw [heq]; intro hb; exact absurd hFwd hb
        exact hPairP j (by omega)
    intro heWs' ml' hL' hPr' hNI' hPair' hm'; apply hJp; clear hJp; dsimp only; apply rd_add_vi
    have hIncP := vkPoly_bv64_add1_toNat (x := kP) (by omega)
    exact ihP (kP + 1, ()) ml' (rd_inc_dec hkPLt (by omega))
      ⟨rd_inc_le hkPLt (by omega), heWs', hL', hPr', hNI', by rw [hIncP]; exact hPair', hm'⟩
  intro hcPGe; dsimp only at hcPGe
  have hPairAll : ∀ j, j < cntBv.toNat →
      let jn := if j + 1 = cntBv.toNat then 0 else j + 1
      let hj := auxWsS.getD j 0#64; let hjn := auxWsS.getD jn 0#64
      heWs0.getD (6 * hj.toNat) 0#64 ≠ vaBv →
        heWsP.getD (6 * hj.toNat + 2) 0#64 = hjn ∧ heWsP.getD (6 * hjn.toNat + 2) 0#64 = hj :=
    fun j hj => hPairP j (by have := vkPoly_ult_false hcPGe; omega)
  have hInv := rd_pinch_involution_of_bwd hVaNe hCntGe2 (by omega) (by omega)
    (hPermS.nodup_iff.mpr hNd0) hIncS hPresP hAltAll hPairAll
  exact hQ 1#64 auxWsS heWsP mlP (Or.inl rfl) hAuxLS hHeLP hPresP hNonIncP
    (by have h := vkPoly_sep_eq_weaken hRStat (by fperm hmP :
          ((array64 auxPtr auxWsS ⋆ array64 hPtr heWsP) ⋆ Eq mStat) mlP); fperm h)
    (fun _ => ⟨hEcNe6, hPermS, hH0S, hOrdAll, hAltAll, hPairAll, hInv⟩) (fun _ => rfl)

#assert_std3 brep_vk_pair_pinch_edge_wp

/-! ## 4. `27e`: `brep_vk_pair_twins_radial_wp` (Tier-1 Full Twin Involution & Completeness) -/

private def RdTopoOk (fWs lWs ws : List (BitVec 64)) (nv np lim : Nat) : Prop :=
  ∀ h, h < lim →
    let lid := (ws.getD (6 * h + 5) 0#64).toNat
    (ws.getD (6 * h) 0#64).toNat < nv ∧ (ws.getD (6 * h + 1) 0#64).toNat < nv ∧
    ws.getD (6 * h) 0#64 ≠ ws.getD (6 * h + 1) 0#64 ∧
    lid < np ∧ (lWs.getD (4 * lid) 0#64).toNat < np ∧
    (fWs.getD (4 * (lWs.getD (4 * lid) 0#64).toNat) 0#64).toNat < np

private def RdPairInv (heWs0 ws : List (BitVec 64)) (nhBv : BitVec 64) (lim : Nat) : Prop :=
  VkPolyHeNonTwinPreserved heWs0 ws nhBv.toNat ∧
  (∀ h, h < nhBv.toNat →
    let tw := (ws.getD (6 * h + 2) 0#64).toNat
    tw = nhBv.toNat ∨
    (tw < nhBv.toNat ∧ tw ≠ h ∧ (ws.getD (6 * tw + 2) 0#64).toNat = h ∧
     ws.getD (6 * tw) 0#64 = ws.getD (6 * h + 1) 0#64 ∧
     ws.getD (6 * tw + 1) 0#64 = ws.getD (6 * h) 0#64)) ∧
  (∀ h, h < lim → (ws.getD (6 * h + 2) 0#64).toNat < nhBv.toNat) ∧
  (∀ h1 h2, h1 < nhBv.toNat → h2 < nhBv.toNat →
    let a1 := ws.getD (6 * h1) 0#64; let b1 := ws.getD (6 * h1 + 1) 0#64
    let a2 := ws.getD (6 * h2) 0#64; let b2 := ws.getD (6 * h2 + 1) 0#64
    ((a1 = a2 ∧ b1 = b2) ∨ (a1 = b2 ∧ b1 = a2)) →
    (ws.getD (6 * h1 + 2) 0#64 = nhBv ↔ ws.getD (6 * h2 + 2) 0#64 = nhBv))

private theorem rd_tok_of_pr {fWs lWs heWs0 wsI ws : List (BitVec 64)} {nv np nh : Nat}
    (hL0 : 6 * nh ≤ heWs0.length)
    (hPrI : VkPolyHeNonTwinPreserved heWs0 wsI nh)
    (hTokI : RdTopoOk fWs lWs wsI nv np nh)
    (hPr : VkPolyHeNonTwinPreserved heWs0 ws nh) : RdTopoOk fWs lWs ws nv np nh := fun h hh => by
  have h0 := rd_he_pres_v0 hPr (by omega : 6 * h < heWs0.length)
  have h1 := rd_he_pres_v1 hPr (by omega : 6 * h + 1 < heWs0.length)
  have h5 := rd_he_pres_lid hPr (by omega : 6 * h + 5 < heWs0.length)
  have h0I := rd_he_pres_v0 hPrI (by omega : 6 * h < heWs0.length)
  have h1I := rd_he_pres_v1 hPrI (by omega : 6 * h + 1 < heWs0.length)
  have h5I := rd_he_pres_lid hPrI (by omega : 6 * h + 5 < heWs0.length)
  dsimp only; rw [h0, h1, h5, ← h0I, ← h1I, ← h5I]; exact hTokI h hh

private theorem rd_filter_len_push {xs : List (BitVec 64)} {cnt : Nat} {j : BitVec 64}
    {p : BitVec 64 → Bool} (hCnt : cnt < xs.length) :
    ((xs.set cnt j).take (cnt + 1) |>.filter p).length =
      ((xs.take cnt).filter p).length + (if p j then 1 else 0) := by
  rw [rd_take_set_append j hCnt, List.filter_append, List.length_append]
  cases h : p j <;> simp [List.filter, h]

public theorem brep_vk_pair_twins_radial_wp (Γ : Env)
    (hPinch : Γ.Has "brep_vk_pair_pinch_edge" brepVkPairPinchEdgeSpec) :
    ∀ xs m Q X, brepVkPairTwinsRadialSpec xs m Q X →
      Func.wp Γ brep_vk_pair_twins_radial.body xs m Q X := by
  dsimp only [brep_vk_pair_twins_radial]
  rintro ⟨bufsPtr, workPtr, nvBv, npBv, nhBv, ⟨⟩⟩ m Q X
    ⟨vPtr, sPtr, fPtr, lPtr, hPtr, auxPtr, vWs, sWs, fWs, lWs, heWs0, auxCap, heCap, R,
     hNv56, hNp56, hNhLeH, hHe56, hAux56, hHeL0, hm0, hRoR, hQ⟩
  obtain ⟨mDyn, mStat, hu0, hd0, hmDyn0, hRStat⟩ := sep_iff.mp (by fperm hm0 :
    ((VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs0) ⋆ R) m)
  rcases hRoR mStat hRStat with ⟨lAuxP, lAuxC, lvP, lsP, lfP, llP, lhP, hGeom⟩
  have hmSt0 : (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs0 ⋆ Eq mStat) m := by
    have h := sep_iff.mpr ⟨mDyn, mStat, hu0, hd0, hmDyn0, rfl⟩; fperm h
  let Pairable :=
    VkPolyRadialPairable vWs sWs fWs lWs heWs0 nvBv.toNat npBv.toNat nhBv.toNat auxCap
  have hRetErr : ∀ rc heWs' m', (rc = 3#64 ∨ rc = 5#64) → heWs'.length = 6 * heCap →
      VkPolyHeNonTwinPreserved heWs0 heWs' nhBv.toNat →
      (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs' ⋆ Eq mStat) m' →
      ¬Pairable → Q (rc, ()) m' := fun rc heWs' m' hrc hL' hPr' hm' hNot =>
    hQ rc heWs' m' (by rcases hrc with rfl | rfl; · exact Or.inr (Or.inl rfl)
                       exact Or.inr (Or.inr rfl)) hL' hPr'
      (by have h := vkPoly_sep_eq_weaken hRStat (by fperm hm' :
            ((VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs') ⋆ Eq mStat) m'); fperm h)
      (fun h1 => by rcases hrc with rfl | rfl <;> cases h1) (fun hP => absurd hP hNot)
  dsimp only [Func.wp, brep_vk_pair_twins_radial_body]
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  apply rd_cmp_jnz
  · intro hcZ; exact hRetErr 3#64 heWs0 m (Or.inl rfl) hHeL0 (rd_he_pres_refl heWs0 _) hmSt0
      (fun hP => by have := congrArg BitVec.toNat (vkPoly_eq_true hcZ); have := hP.1; omega)
  intro hcNhNz
  have hNhGe1 : 1 ≤ nhBv.toNat := by
    have : nhBv.toNat ≠ 0 := fun h => vkPoly_eq_false hcNhNz (BitVec.eq_of_toNat_eq h); omega
  apply rd_cmp_jnz
  · intro hcGt; exact hRetErr 3#64 heWs0 m (Or.inl rfl) hHeL0 (rd_he_pres_refl heWs0 _) hmSt0
      (fun hP => by
        have h1 := vkPoly_ugt_true hcGt
        rw [show (2097152 : BitVec 64).toNat = 2097152 from rfl] at h1
        have := hP.2.1; unfold vkPolyMaxHes at this; omega)
  intro hcNhMax
  have hNhLeMax : nhBv.toNat ≤ vkPolyMaxHes := by
    have := vkPoly_ugt_false hcNhMax
    rw [show (2097152 : BitVec 64).toNat = 2097152 from rfl] at this; unfold vkPolyMaxHes; omega
  apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lhP)
  floop_inv (inv := fun (i, ()) mlI => i.toNat ≤ nhBv.toNat ∧
      ∃ heWsI : List (BitVec 64), heWsI.length = 6 * heCap ∧
        VkPolyHeNonTwinPreserved heWs0 heWsI nhBv.toNat ∧
        RdTopoOk fWs lWs heWsI nvBv.toNat npBv.toNat i.toNat ∧
        (∀ h, h < i.toNat → heWsI.getD (6 * h + 2) 0#64 = nhBv) ∧
        (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWsI ⋆ Eq mStat) mlI)
    (μ := fun (i, ()) => nhBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, heWs0, hHeL0, rd_he_pres_refl heWs0 _,
      fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => False.elim (Nat.not_lt_zero _ h), hmSt0⟩
  rename_i mlI ihI hiLe heWsI hHeLI hPrI hTokI hUnpI hmI
  apply rd_cmp_vv_jnz
  · intro hcILt
    have hiLt : i.toNat < nhBv.toNat := vkPoly_ult_true hcILt
    have hmHeI : (array64 hPtr heWsI ⋆ (VkPolyWordsBuf auxPtr auxCap ⋆ Eq mStat)) mlI := by
      fperm hmI
    let iv0 := heWsI.getD (6 * i.toNat) 0#64; let iv1 := heWsI.getD (6 * i.toNat + 1) 0#64
    let ilid := heWsI.getD (6 * i.toNat + 5) 0#64
    have hv0Eq := rd_he_pres_v0 hPrI (by omega : 6 * i.toNat < heWs0.length)
    have hv1Eq := rd_he_pres_v1 hPrI (by omega : 6 * i.toNat + 1 < heWs0.length)
    have hlidEq := rd_he_pres_lid hPrI (by omega : 6 * i.toNat + 5 < heWs0.length)
    apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_he0 i (by omega) hmHeI)
    apply rd_cmp_vv_jnz
    · intro hc; exact hRetErr 3#64 heWsI mlI (Or.inl rfl) hHeLI hPrI hmI (fun hP => by
        have h1 := vkPoly_uge_true hc; have h2 := (hP.2.2.1 i.toNat hiLt).1
        rw [← hv0Eq] at h2; omega)
    intro hcV0
    have hiv0 : iv0.toNat < nvBv.toNat := by have := vkPoly_uge_false hcV0; dsimp only [iv0]; omega
    apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
    apply vkPoly_wp_load64 (rd_load_he_off i 1 (by omega) hmHeI); apply rd_cmp_vv_jnz
    · intro hc; exact hRetErr 3#64 heWsI mlI (Or.inl rfl) hHeLI hPrI hmI (fun hP => by
        have h1 := vkPoly_uge_true hc; have h2 := (hP.2.2.1 i.toNat hiLt).2.1
        rw [← hv1Eq] at h2; omega)
    intro hcV1
    have hiv1 : iv1.toNat < nvBv.toNat := by have := vkPoly_uge_false hcV1; dsimp only [iv1]; omega
    apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_he0 i (by omega) hmHeI)
    apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
    apply vkPoly_wp_load64 (rd_load_he_off i 1 (by omega) hmHeI); apply rd_cmp_vv_jnz
    · intro hc; exact hRetErr 3#64 heWsI mlI (Or.inl rfl) hHeLI hPrI hmI (fun hP => by
        have h0 := vkPoly_eq_true hc; have h1 := (hP.2.2.1 i.toNat hiLt).2.2.1
        rw [← hv0Eq, ← hv1Eq] at h1; exact h1 h0)
    intro hcVNe; have hivNe : iv0 ≠ iv1 := vkPoly_eq_false hcVNe
    apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
    apply vkPoly_wp_load64 (rd_load_he_off i 5 (by omega) hmHeI); apply rd_cmp_vv_jnz
    · intro hc; exact hRetErr 3#64 heWsI mlI (Or.inl rfl) hHeLI hPrI hmI (fun hP => by
        have h1 := vkPoly_uge_true hc; have h2 := (hP.2.2.1 i.toNat hiLt).2.2.2.1
        rw [← hlidEq] at h2; omega)
    intro hcLid
    have hilid : ilid.toNat < npBv.toNat := by
      have := vkPoly_uge_false hcLid; dsimp only [ilid]; omega
    have hFidEq : lPtr + ilid * 32 = lPtr + BitVec.ofNat 64 (8 * (4 * ilid.toNat)) := by
      rw [rd_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmI llP); apply rd_mul_vi
    apply rd_add_vv
    apply vkPoly_wp_load64
      (vkPoly_load_eq hmI (by rw [hFidEq]; exact hGeom.2.2.2.2.2.2.2 _ (by omega)))
    apply rd_cmp_vv_jnz
    · intro hc; exact hRetErr 3#64 heWsI mlI (Or.inl rfl) hHeLI hPrI hmI (fun hP => by
        have h1 := vkPoly_uge_true hc; have h2 := (hP.2.2.1 i.toNat hiLt).2.2.2.2.1
        rw [← hlidEq] at h2; change (lWs.getD (4 * ilid.toNat) 0#64).toNat < _ at h2; omega)
    intro hcFid
    have hifid : (lWs.getD (4 * ilid.toNat) 0#64).toNat < npBv.toNat := by
      have := vkPoly_uge_false hcFid; omega
    have hSidEq : fPtr + lWs.getD (4 * ilid.toNat) 0#64 * 32 =
        fPtr + BitVec.ofNat 64 (8 * (4 * (lWs.getD (4 * ilid.toNat) 0#64).toNat)) := by
      rw [rd_mul_stride]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmI lfP); apply rd_mul_vi
    apply rd_add_vv
    apply vkPoly_wp_load64
      (vkPoly_load_eq hmI (by rw [hSidEq]; exact hGeom.2.2.2.2.2.2.1 _ (by omega)))
    apply rd_cmp_vv_jnz
    · intro hc; exact hRetErr 3#64 heWsI mlI (Or.inl rfl) hHeLI hPrI hmI (fun hP => by
        have h1 := vkPoly_uge_true hc; have h2 := (hP.2.2.1 i.toNat hiLt).2.2.2.2.2
        rw [← hlidEq] at h2
        change (fWs.getD (4 * (lWs.getD (4 * ilid.toNat) 0#64).toNat) 0#64).toNat < _ at h2; omega)
    intro hcSid
    have hisid : (fWs.getD (4 * (lWs.getD (4 * ilid.toNat) 0#64).toNat) 0#64).toNat <
        npBv.toNat := by have := vkPoly_uge_false hcSid; omega
    have ⟨hStTw, hmI1⟩ := vkPoly_stOff i 6 2 nhBv (by decide) (by omega) hmHeI
    apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_store64 hStTw
    apply rd_add_vi
    have hPr1 := rd_he_pres_trans (by omega) hPrI (rd_he_set_twin_nonTwin nhBv hiLt)
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ihI (i + 1, ()) _ (rd_inc_dec hiLt (by omega))
      ⟨rd_inc_le hiLt (by omega), _, by simp [hHeLI], hPr1, fun h hh => ?_, fun h hh => ?_,
       by fperm hmI1⟩
    · rw [hInc] at hh; have hSetP := rd_he_set_twin_nonTwin (ws := heWsI) nhBv hiLt
      dsimp only
      rw [rd_he_pres_v0 (h := h) hSetP (by omega), rd_he_pres_v1 (h := h) hSetP (by omega),
          rd_he_pres_lid (h := h) hSetP (by omega)]
      by_cases heq : h = i.toNat; · subst heq; exact ⟨hiv0, hiv1, hivNe, hilid, hifid, hisid⟩
      exact hTokI h (by omega)
    · rw [hInc] at hh; by_cases heq : h = i.toNat
      · subst heq; exact vkPoly_getD_set_self heWsI (by omega) nhBv
      · rw [vkPoly_getD_set_ne heWsI (by omega) nhBv]; exact hUnpI h (by omega)
  -- Init loop done (`i = nh`): outer pairing loop `while (i2 < n_hes)`
  intro hcIGe; dsimp only at hcIGe
  have hiEq : i.toNat = nhBv.toNat := by have := vkPoly_ult_false hcIGe; omega
  have hTokAll : RdTopoOk fWs lWs heWsI nvBv.toNat npBv.toNat nhBv.toNat := hiEq ▸ hTokI
  floop_inv (inv := fun (i2, ()) mlO => i2.toNat ≤ nhBv.toNat ∧
      ∃ heWsO : List (BitVec 64), heWsO.length = 6 * heCap ∧ RdPairInv heWs0 heWsO nhBv i2.toNat ∧
        (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWsO ⋆ Eq mStat) mlO)
    (μ := fun (i2, ()) => nhBv.toNat - i2.toNat)
  · fjump; refine ⟨Nat.zero_le _, heWsI, hHeLI,
      ⟨hPrI, fun h hh => Or.inl (by rw [hUnpI h (by omega)]),
       fun _ h => False.elim (Nat.not_lt_zero _ h),
       fun h1 h2 hh1 hh2 _ => by rw [hUnpI h1 (by omega), hUnpI h2 (by omega)]⟩, hmI⟩
  rename_i mlO ihO hi2Le heWsO hHeLO hPInvO hmO
  apply rd_cmp_vv_jnz
  · intro hcI2Lt
    have hi2Lt : i2.toNat < nhBv.toNat := vkPoly_ult_true hcI2Lt
    have hTokO := rd_tok_of_pr (by omega) hPrI hTokAll hPInvO.1
    have hmHeO : (array64 hPtr heWsO ⋆ (VkPolyWordsBuf auxPtr auxCap ⋆ Eq mStat)) mlO := by
      fperm hmO
    intro Jo ⟨hJo, _⟩
    suffices hNextO : ∀ heWs' ml', heWs'.length = 6 * heCap →
        RdPairInv heWs0 heWs' nhBv (i2.toNat + 1) →
        (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs' ⋆ Eq mStat) ml' → Jo.1 () ml' by
      apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
      apply vkPoly_wp_load64 (rd_load_he_off i2 2 (by omega) hmHeO)
      apply rd_cmp_vv_jnz
      · intro hcUnp
        have hI2Unp : heWsO.getD (6 * i2.toNat + 2) 0#64 = nhBv := vkPoly_eq_true hcUnp
        apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_he0 i2 (by omega) hmHeO)
        apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
        apply vkPoly_wp_load64 (rd_load_he_off i2 1 (by omega) hmHeO)
        let u0 := heWsO.getD (6 * i2.toNat) 0#64; let u1 := heWsO.getD (6 * i2.toNat + 1) 0#64
        have hu0Eq := rd_he_pres_v0 hPInvO.1 (by omega : 6 * i2.toNat < heWs0.length)
        have hu1Eq := rd_he_pres_v1 hPInvO.1 (by omega : 6 * i2.toNat + 1 < heWs0.length)
        have hU0Lt := (hTokO i2.toNat hi2Lt).1; have hU1Lt := (hTokO i2.toNat hi2Lt).2.1
        have hUNe := (hTokO i2.toNat hi2Lt).2.2.1
        intro Jsw ⟨hJsw, _⟩
        suffices hSw : ∀ va vb : BitVec 64,
            va = (if u0.toNat > u1.toNat then u1 else u0) →
            vb = (if u0.toNat > u1.toNat then u0 else u1) → Jsw.1 (va, vb, ()) mlO by
          apply rd_cmp_vv_jnz
          · intro hcGt; have hgt : u0.toNat > u1.toNat := vkPoly_ugt_true hcGt
            exact hSw u1 u0 (by simp [hgt]) (by simp [hgt])
          · intro hcLe; have hle : ¬(u0.toNat > u1.toNat) := by have := vkPoly_ugt_false hcLe; omega
            exact hSw u0 u1 (by simp [hle]) (by simp [hle])
        intro va vb hVaDef hVbDef; apply hJsw; clear hJsw; dsimp only
        have hVaNe : va ≠ vb := by
          rw [hVaDef, hVbDef]; split; · exact hUNe.symm
          exact hUNe
        have hVaLt : va.toNat < nvBv.toNat := by rw [hVaDef]; split <;> assumption
        have hVbLt : vb.toNat < nvBv.toNat := by rw [hVbDef]; split <;> assumption
        have hI2Inc0 :
            (heWs0.getD (6 * i2.toNat) 0#64 = va ∧ heWs0.getD (6 * i2.toNat + 1) 0#64 = vb) ∨
            (heWs0.getD (6 * i2.toNat) 0#64 = vb ∧ heWs0.getD (6 * i2.toNat + 1) 0#64 = va) := by
          rw [hVaDef, hVbDef, ← hu0Eq, ← hu1Eq]; split; · exact Or.inr ⟨rfl, rfl⟩
          exact Or.inl ⟨rfl, rfl⟩
        obtain ⟨mA, mRest, huA, hdA, ⟨auxWs0, hAuxL0, hAuxA0⟩, hRest⟩ := sep_iff.mp (by fperm hmO :
          (VkPolyWordsBuf auxPtr auxCap ⋆ (array64 hPtr heWsO ⋆ Eq mStat)) mlO)
        have hmScan0 : (array64 auxPtr auxWs0 ⋆ array64 hPtr heWsO ⋆ Eq mStat) mlO := by
          have h := sep_iff.mpr ⟨mA, mRest, huA, hdA, hAuxA0, hRest⟩; fperm h
        floop_inv (inv := fun (cnt, fwd, bwd, j, ()) mlJ =>
            j.toNat ≤ nhBv.toNat ∧ cnt.toNat ≤ auxCap ∧ cnt.toNat = fwd.toNat + bwd.toNat ∧
            ∃ auxWsJ : List (BitVec 64), auxWsJ.length = auxCap ∧
              auxWsJ.take cnt.toNat = vkPolyRadialIncident heWs0 j.toNat va vb ∧
              fwd.toNat = ((auxWsJ.take cnt.toNat).filter
                (fun idx => decide (heWs0.getD (6 * idx.toNat) 0#64 = va))).length ∧
              bwd.toNat = ((auxWsJ.take cnt.toNat).filter
                (fun idx => decide (heWs0.getD (6 * idx.toNat) 0#64 ≠ va))).length ∧
              (array64 auxPtr auxWsJ ⋆ array64 hPtr heWsO ⋆ Eq mStat) mlJ)
          (μ := fun (_, _, _, j, ()) => nhBv.toNat - j.toNat)
        · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, auxWs0, hAuxL0,
            by simp [rd_incident_zero], by simp, by simp, hmScan0⟩
        rename_i mlJ ihJ hjLe hcntLe hcntSum auxWsJ hAuxLJ hIncJ hFwdJ hBwdJ hmJ
        have hPackAux : ∀ {aW hW m'}, aW.length = auxCap →
            (array64 auxPtr aW ⋆ array64 hPtr hW ⋆ Eq mStat) m' →
            (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr hW ⋆ Eq mStat) m' :=
          fun {aW hW m'} hL hm' => by
            have h1 : (VkPolyWordsBuf auxPtr auxCap ⋆ (array64 hPtr hW ⋆ Eq mStat)) m' :=
              sep_mono (fun _ ha => (⟨aW, hL, ha⟩ : VkPolyWordsBuf auxPtr auxCap _))
                (by fperm hm' : (array64 auxPtr aW ⋆ (array64 hPtr hW ⋆ Eq mStat)) m')
            fperm h1
        apply rd_cmp_vv_jnz
        · intro hcJLt
          have hjLt : j.toNat < nhBv.toNat := vkPoly_ult_true hcJLt
          have hmHeJ : (array64 hPtr heWsO ⋆ (array64 auxPtr auxWsJ ⋆ Eq mStat)) mlJ := by fperm hmJ
          have hjv0Eq := rd_he_pres_v0 hPInvO.1 (by omega : 6 * j.toNat < heWs0.length)
          have hjv1Eq := rd_he_pres_v1 hPInvO.1 (by omega : 6 * j.toNat + 1 < heWs0.length)
          apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_load64 (rd_load_he0 j (by omega) hmHeJ)
          apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
          apply vkPoly_wp_load64 (rd_load_he_off j 1 (by omega) hmHeJ)
          have hIncNext := rd_incident_succ heWs0 j.toNat va vb
          have hIncJ1 := vkPoly_bv64_add1_toNat (x := j) (by omega)
          intro Jm ⟨hJm, _⟩
          have hSkipJ : ¬((heWs0.getD (6 * j.toNat) 0#64 = va ∧
              heWs0.getD (6 * j.toNat + 1) 0#64 = vb) ∨
              (heWs0.getD (6 * j.toNat) 0#64 = vb ∧ heWs0.getD (6 * j.toNat + 1) 0#64 = va)) →
              Jm.1 (cnt, fwd, bwd, ()) mlJ := fun hNotInc => hJm _ mlJ (by
            apply rd_add_vi
            refine ihJ (cnt, fwd, bwd, j + 1, ()) mlJ (rd_inc_dec hjLt (by omega))
              ⟨rd_inc_le hjLt (by omega), hcntLe, hcntSum, auxWsJ, hAuxLJ, ?_, hFwdJ, hBwdJ, hmJ⟩
            rw [hIncJ1, hIncNext]; simp only [hNotInc, ↓reduceIte, hIncJ])
          intro Jhit ⟨hJhit, _⟩
          have hHit : ((heWs0.getD (6 * j.toNat) 0#64 = va ∧
              heWs0.getD (6 * j.toNat + 1) 0#64 = vb) ∨
              (heWs0.getD (6 * j.toNat) 0#64 = vb ∧ heWs0.getD (6 * j.toNat + 1) 0#64 = va)) →
              Jhit.1 () mlJ := fun hIsInc => hJhit () mlJ (by
            apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi
            apply vkPoly_wp_load64 (rd_load_he_off j 2 (by omega) hmHeJ)
            apply rd_cmp_vv_jnz
            · intro hcTwNe; exfalso
              have hSame : (heWsO.getD (6 * i2.toNat) 0#64 = heWsO.getD (6 * j.toNat) 0#64 ∧
                  heWsO.getD (6 * i2.toNat + 1) 0#64 = heWsO.getD (6 * j.toNat + 1) 0#64) ∨
                 (heWsO.getD (6 * i2.toNat) 0#64 = heWsO.getD (6 * j.toNat + 1) 0#64 ∧
                  heWsO.getD (6 * i2.toNat + 1) 0#64 = heWsO.getD (6 * j.toNat) 0#64) := by
                rw [hu0Eq, hu1Eq, hjv0Eq, hjv1Eq]
                rcases hI2Inc0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hIsInc with ⟨c, d⟩ | ⟨c, d⟩
                · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
                · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
                · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
                · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
              exact vkPoly_ne_true hcTwNe
                ((hPInvO.2.2.2 i2.toNat j.toNat hi2Lt hjLt hSame).mp hI2Unp)
            intro _; apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmJ lAuxC)
            apply rd_cmp_vv_jnz
            · intro hcFull
              refine hRetErr 5#64 heWsO mlJ (Or.inr rfl) hHeLO hPInvO.1 (hPackAux hAuxLJ hmJ)
                (fun hP => ?_)
              have hCGe : auxCap ≤ cnt.toNat := by
                have := vkPoly_uge_true hcFull; rwa [vkPoly_bv64_ofNat_toNat (by omega)] at this
              have hP2 := (hP.2.2.2 i2.toNat hi2Lt).1
              rw [← hu0Eq, ← hu1Eq, ← hVaDef, ← hVbDef] at hP2
              have hMono := rd_incident_len_mono (heWs := heWs0) (va := va) (vb := vb)
                (by omega : j.toNat + 1 ≤ nhBv.toNat)
              have hLenJ : (vkPolyRadialIncident heWs0 j.toNat va vb).length = cnt.toNat := by
                rw [← hIncJ, List.length_take]; omega
              rw [hIncNext] at hMono; simp only [hIsInc, ↓reduceIte, List.length_append,
                List.length_singleton, hLenJ] at hMono; omega
            intro hcFitA; dsimp only at hcFitA
            have hcntLtA : cnt.toNat < auxCap := by
              have := vkPoly_uge_false hcFitA
              rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
            have ⟨hStA, hmJ1⟩ := vkPoly_stFlat cnt j (by omega)
              (by fperm hmJ : (array64 auxPtr auxWsJ ⋆ (array64 hPtr heWsO ⋆ Eq mStat)) mlJ)
            apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmJ lAuxP)
            apply rd_mul_vi; apply rd_add_vv; apply vkPoly_wp_store64 hStA; apply rd_add_vi
            have hIncC := vkPoly_bv64_add1_toNat (x := cnt) (by omega)
            have hIncF := vkPoly_bv64_add1_toNat (x := fwd) (by omega)
            have hIncB := vkPoly_bv64_add1_toNat (x := bwd) (by omega)
            have hTakeN : (auxWsJ.set cnt.toNat j).take (cnt + 1).toNat =
                vkPolyRadialIncident heWs0 (j + 1).toNat va vb := by
              rw [hIncC, rd_take_set_append j (by omega), hIncJ, hIncJ1, hIncNext,
                BitVec.eq_of_toNat_eq (by simp : (BitVec.ofNat 64 j.toNat).toNat = j.toNat)]
              simp only [hIsInc, ↓reduceIte]
            intro Jfb ⟨hJfb, _⟩
            have hFb : ∀ f' b' : BitVec 64, (cnt + 1).toNat = f'.toNat + b'.toNat →
                f'.toNat = (((auxWsJ.set cnt.toNat j).take (cnt + 1).toNat).filter
                  (fun idx => decide (heWs0.getD (6 * idx.toNat) 0#64 = va))).length →
                b'.toNat = (((auxWsJ.set cnt.toNat j).take (cnt + 1).toNat).filter
                  (fun idx => decide (heWs0.getD (6 * idx.toNat) 0#64 ≠ va))).length →
                Jfb.1 (f', b', ()) (storeMem mlJ i64 (auxPtr + cnt * 8) j) :=
              fun f' b' hSum' hF' hB' => hJfb _ _ (hJm _ _ (by
                apply rd_add_vi
                exact ihJ (cnt + 1, f', b', j + 1, ()) _ (rd_inc_dec hjLt (by omega))
                  ⟨rd_inc_le hjLt (by omega), by rw [hIncC]; omega, hSum', _, by simp [hAuxLJ],
                   hTakeN, hF', hB', by fperm hmJ1⟩))
            apply rd_cmp_vv_jnz
            · intro hcF; have hF : heWs0.getD (6 * j.toNat) 0#64 = va := by
                rw [← hjv0Eq]; exact vkPoly_eq_true hcF
              apply rd_add_vi; refine hFb (fwd + 1) bwd (by rw [hIncC, hIncF]; omega) ?_ ?_
              · rw [hIncC, rd_filter_len_push (by omega), decide_eq_true hF, ← hFwdJ, hIncF]; simp
              · rw [hIncC, rd_filter_len_push (by omega),
                  decide_eq_false (fun hn => hn hF), ← hBwdJ]; simp
            · intro hcB; have hB : heWs0.getD (6 * j.toNat) 0#64 ≠ va := by
                rw [← hjv0Eq]; exact vkPoly_eq_false hcB
              apply rd_add_vi; refine hFb fwd (bwd + 1) (by rw [hIncC, hIncB]; omega) ?_ ?_
              · rw [hIncC, rd_filter_len_push (by omega), decide_eq_false hB, ← hFwdJ]; simp
              · rw [hIncC, rd_filter_len_push (by omega), decide_eq_true hB, ← hBwdJ, hIncB]; simp)
          intro Jrhs ⟨hJrhs, _⟩
          have hRhs : ¬(heWs0.getD (6 * j.toNat) 0#64 = va ∧
              heWs0.getD (6 * j.toNat + 1) 0#64 = vb) → Jrhs.1 () mlJ :=
            fun hNotL => hJrhs () mlJ (by
            apply rd_cmp_vv_jnz
            · intro h1; apply rd_cmp_vv_jnz
              · intro h2
                exact hHit (Or.inr ⟨hjv0Eq ▸ vkPoly_eq_true h1, hjv1Eq ▸ vkPoly_eq_true h2⟩)
              · intro h2; exact hSkipJ (by rintro (hl | hr); · exact hNotL hl
                                           exact vkPoly_eq_false h2 (hjv1Eq.symm ▸ hr.2))
            · intro h1; exact hSkipJ (by rintro (hl | hr); · exact hNotL hl
                                         exact vkPoly_eq_false h1 (hjv0Eq.symm ▸ hr.1)))
          apply rd_cmp_vv_jnz
          · intro h1; apply rd_cmp_vv_jnz
            · intro h2; exact hHit (Or.inl ⟨hjv0Eq ▸ vkPoly_eq_true h1, hjv1Eq ▸ vkPoly_eq_true h2⟩)
            · intro h2; exact hRhs (fun hl => vkPoly_eq_false h2 (hjv1Eq.symm ▸ hl.2))
          · intro h1; exact hRhs (fun hl => vkPoly_eq_false h1 (hjv0Eq.symm ▸ hl.1))
        -- Scan loop done (`j = nh`): fast path (`fwd == 1`) vs pinch path (`fwd >= 2`)
        intro hcJGe; dsimp only at hcJGe
        have hjEq : j.toNat = nhBv.toNat := by have := vkPoly_ult_false hcJGe; omega
        rw [hjEq] at hIncJ
        have hFail3J : ¬Pairable → Q (3#64, ()) mlJ :=
          hRetErr 3#64 heWsO mlJ (Or.inl rfl) hHeLO hPInvO.1 (hPackAux hAuxLJ hmJ)
        apply rd_cmp_jnz
        · intro hcF0; dsimp only at hcF0; exact hFail3J (fun hP => by
            have hP2 := (hP.2.2.2 i2.toNat hi2Lt).2.1
            rw [← hu0Eq, ← hu1Eq, ← hVaDef, ← hVbDef, ← hIncJ, ← hFwdJ] at hP2
            have := congrArg BitVec.toNat (vkPoly_eq_true hcF0); omega)
        intro hcFwdNz; dsimp only at hcFwdNz; apply rd_cmp_vv_jnz
        · intro hcNe; dsimp only at hcNe; exact hFail3J (fun hP => by
            have hP2 := (hP.2.2.2 i2.toNat hi2Lt).2.2.1
            rw [← hu0Eq, ← hu1Eq, ← hVaDef, ← hVbDef, ← hIncJ, ← hFwdJ, ← hBwdJ] at hP2
            exact vkPoly_ne_true hcNe (BitVec.eq_of_toNat_eq hP2))
        intro hcFwdEqBwd; dsimp only at hcFwdEqBwd
        have hFwdPos : 1 ≤ fwd.toNat := by
          have : fwd.toNat ≠ 0 := fun h => vkPoly_eq_false hcFwdNz (BitVec.eq_of_toNat_eq h); omega
        have hFwdEq : fwd.toNat = bwd.toNat := congrArg BitVec.toNat (vkPoly_ne_false hcFwdEqBwd)
        intro Jf1 ⟨hJf1, _⟩
        have hNextF1 : ∀ heWs' ml', heWs'.length = 6 * heCap →
            RdPairInv heWs0 heWs' nhBv (i2.toNat + 1) →
            (VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWs' ⋆ Eq mStat) ml' → Jf1.1 () ml' :=
          fun heWs' ml' hL' hP' hm' => hJf1 () ml' (hNextO heWs' ml' hL' hP' hm')
        apply rd_cmp_jnz
        · intro hcFwd1; dsimp only at hcFwd1
          have hFwd1 : fwd.toNat = 1 := by
            have := congrArg BitVec.toNat (vkPoly_eq_true hcFwd1); simpa using this
          have hCnt2 : cnt.toNat = 2 := by omega
          rw [hCnt2] at hIncJ hFwdJ hBwdJ
          let h0 := auxWsJ.getD 0 0#64; let h1 := auxWsJ.getD 1 0#64
          have hH0Lt : h0.toNat < nhBv.toNat := ((rd_incident_mem_iff (by omega)).mp
            (hIncJ ▸ rd_mem_take_of_lt (by omega) (by omega))).1
          have hH1Lt : h1.toNat < nhBv.toNat := ((rd_incident_mem_iff (by omega)).mp
            (hIncJ ▸ rd_mem_take_of_lt (by omega) (by omega))).1
          have hmAuxF : (array64 auxPtr auxWsJ ⋆ (array64 hPtr heWsO ⋆ Eq mStat)) mlJ := by
            fperm hmJ
          apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmJ lAuxP)
          apply rd_sext32; apply rd_mul_vi; apply rd_add_vv
          apply vkPoly_wp_load64 (rd_load_aux_sext 0#32 0 rfl (by omega) rfl hmAuxF)
          apply rd_add_vi; apply vkPoly_wp_load64 (vkPoly_load_eq hmJ lAuxP)
          apply rd_sext32; apply rd_mul_vi; apply rd_add_vv
          apply vkPoly_wp_load64 (rd_load_aux_sext 1#32 1 rfl (by omega) rfl hmAuxF)
          have hmHeF : (array64 hPtr heWsO ⋆ (array64 auxPtr auxWsJ ⋆ Eq mStat)) mlJ := by fperm hmJ
          have ⟨hSt1, hmF1⟩ := vkPoly_stOff h0 6 2 h1 (by decide) (by omega) hmHeF
          have ⟨hSt2, hmF2⟩ := vkPoly_stOff h1 6 2 h0 (by decide) (by simp [hHeLO]; omega) hmF1
          apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_store64 hSt1
          apply rd_mul_vi; apply rd_add_vv; apply rd_add_vi; apply vkPoly_wp_store64 hSt2
          exact hNextF1 _ _ (by simp [hHeLO])
            (rd_twins_fast_step hVaNe hNhLeH hHe56 hHeL0 hHeLO (by omega) hi2Lt hI2Inc0
              hIncJ (by rw [← hFwdJ, hFwd1]) (by rw [← hBwdJ]; omega) hPInvO.1 hPInvO.2.1
              hPInvO.2.2.1 hPInvO.2.2.2) (hPackAux hAuxLJ (by fperm hmF2))
        · intro hcFwdGt1; dsimp only at hcFwdGt1
          have hFwdGe2 : 2 ≤ fwd.toNat := by
            have : fwd.toNat ≠ 1 :=
              fun h => vkPoly_eq_false hcFwdGt1 (BitVec.eq_of_toNat_eq (by omega))
            omega
          apply wp_call_of_spec; apply hPinch; dsimp only [vals, Arg.val]
          refine ⟨vPtr, sPtr, fPtr, lPtr, hPtr, auxPtr, vWs, sWs, fWs, lWs, auxWsJ, heWsO,
            nvBv.toNat, npBv.toNat, nhBv.toNat, auxCap, heCap, Eq mStat, hVaNe, hVaLt, hVbLt,
            by omega, hcntLe, hAux56, hNhLeH, hHe56, hNv56, hNp56, hAuxLJ, hHeLO,
            by rw [hIncJ]; exact rd_incident_nodup heWs0 (by omega) va vb,
            fun k hk => by
              have hm := (rd_incident_mem_iff (by omega)).mp
                (hIncJ ▸ rd_mem_take_of_lt hk (by omega))
              refine ⟨hm.1, ?_⟩
              rw [rd_he_pres_v0 hPInvO.1 (by omega), rd_he_pres_v1 hPInvO.1 (by omega)]; exact hm.2,
            fun h hh => let t := hTokO h hh; ⟨t.1, t.2.1, t.2.2.2⟩, hmJ,
            fun mR hmR => by rw [← hmR]; exact ⟨lAuxP, lvP, lsP, lfP, llP, lhP, hGeom⟩,
            fun rcP auxWs' heWs' mP hRcP hAL' hHL' hPrP hNIP hmP hOkP hCompP => ?_⟩
          apply rd_cmp_jnz
          · intro hcNe1
            have hErr : rcP = 3#64 ∨ rcP = 5#64 := by
              rcases hRcP with rfl | rfl; · exact absurd rfl (vkPoly_ne_true hcNe1)
              exact Or.inl rfl
            refine hRetErr rcP heWs' mP hErr hHL' (rd_he_pres_trans (by omega) hPInvO.1 hPrP)
              (hPackAux hAL' hmP) (fun hP => ?_)
            have hPV0 := (hP.2.2.2 i2.toNat hi2Lt).2.2.2
            rw [← hu0Eq, ← hu1Eq, ← hVaDef, ← hVbDef, ← hIncJ, ← hFwdJ] at hPV0
            exact vkPoly_ne_true hcNe1 (hCompP (rd_he_nonTwin_pinchValid_congr (by omega) hPInvO.1
              (fun x hx => ((rd_incident_mem_iff (by omega)).mp (hIncJ ▸ hx)).1) (hPV0 hFwdGe2)))
          · intro hcEq1
            have ⟨_, hPermP, _, _, _, _, hInvP⟩ := hOkP (vkPoly_ne_false hcEq1)
            exact hNextF1 heWs' mP hHL' (rd_twins_pinch_step hNhLeH hHe56 hHeL0 hHeLO (by omega)
              (by omega) hi2Lt hI2Inc0 hIncJ hPermP hPInvO.1 hPrP hNIP hInvP hPInvO.2.1
              hPInvO.2.2.1 hPInvO.2.2.2) (hPackAux hAL' hmP)
      · intro hcPaired
        have hI2TwLt : (heWsO.getD (6 * i2.toNat + 2) 0#64).toNat < nhBv.toNat := by
          rcases hPInvO.2.1 i2.toNat hi2Lt with hEq | hLt
          · exact absurd (BitVec.eq_of_toNat_eq hEq) (vkPoly_eq_false hcPaired)
          · exact hLt.1
        refine hNextO heWsO mlO hHeLO ⟨hPInvO.1, hPInvO.2.1, fun h hh => ?_, hPInvO.2.2.2⟩ hmO
        by_cases heq : h = i2.toNat; · subst heq; exact hI2TwLt
        exact hPInvO.2.2.1 h (by omega)
    intro heWs' ml' hHL' hP' hm'; apply hJo; clear hJo; dsimp only; apply rd_add_vi
    have hIncO := vkPoly_bv64_add1_toNat (x := i2) (by omega)
    exact ihO (i2 + 1, ()) ml' (rd_inc_dec hi2Lt (by omega))
      ⟨rd_inc_le hi2Lt (by omega), heWs', hHL', by rw [hIncO]; exact hP', hm'⟩
  intro hcO2Ge; dsimp only at hcO2Ge
  have hi2Eq : i2.toNat = nhBv.toNat := by have := vkPoly_ult_false hcO2Ge; omega
  have hTokFin := rd_tok_of_pr (by omega) hPrI hTokAll hPInvO.1
  refine hQ 1#64 heWsO mlO (Or.inl rfl) hHeLO hPInvO.1
    (by have h := vkPoly_sep_eq_weaken hRStat (by fperm hmO :
          ((VkPolyWordsBuf auxPtr auxCap ⋆ array64 hPtr heWsO) ⋆ Eq mStat) mlO); fperm h)
    (fun _ => ⟨hNhGe1, hNhLeMax, fun h hh => ?_⟩) (fun _ => rfl)
  have hLt := hPInvO.2.2.1 h (by omega); have hT := hTokFin h hh
  rcases hPInvO.2.1 h hh with hEq | ⟨h1, h2, h3, h4, h5⟩
  · omega
  · exact ⟨hT.1, hT.2.1, hT.2.2.1, h1, h2, h3, h4, h5⟩

#assert_std3 brep_vk_pair_twins_radial_wp

end LeanQbe.T.Examples.BRep.Proofs
