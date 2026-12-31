/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 4 Stage-4 Vertical-Ray Hole-Climb DCEL WP Proof (`VKernelCurvedSsiDcelRayWp`, 1 Fn)

Proves 100% Tier-1 full functional `byteSem` WP specifications for:
- `brep_vkssi_dcel_extract_cycles_wp` (fn 22b: exact canonical ascending-`repHe` cycle partition
  `VkSsiStage3CyclesOk`, extreme-vertex `vkSsiCycleIsCcwRef` orientation, and CCW outer painting)
- `brep_vkssi_dcel_ray_climb_cw_wp` (fn 23a: exact vertical-ray hole enclosure climb matching
  `vkSsiRayClimbCwRef`)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

private theorem dcc_ne_f {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = false) :
    a = b := Classical.byContradiction (of_decide_eq_false h)

private theorem dcc_ne_t {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = true) :
    a ≠ b := of_decide_eq_true h

private theorem dcc_eq_f {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = false) :
    a ≠ b := of_decide_eq_false h

private theorem dcc_eq_t {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = true) :
    a = b := of_decide_eq_true h

private theorem dcc_ult_t {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = true) :
    a.toNat < b.toNat := vkSsi_ult_true h

private theorem dcc_ult_f {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = false) :
    b.toNat ≤ a.toNat := vkSsi_ult_false h

private theorem dcc_ugt_f {a b : BitVec 64} (h : (CmpOp.ugt.evalBits a b, ()).fst = false) :
    a.toNat ≤ b.toNat := vkSsi_ugt_false h

private theorem dcc_uge_f {a b : BitVec 64} (h : (CmpOp.uge.evalBits a b, ()).fst = false) :
    a.toNat < b.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (b ≤ a) := fun hle => by
    have h2 : b.ule a = true := BitVec.ule_iff_le.mpr hle
    rw [h2] at h; cases h
  rw [BitVec.le_def] at h1; omega

private theorem dcc_zero_lt_u32 : (0 : Nat) < 2 ^ 32 := by decide

private theorem dcc_getD_eq {α : Type} [Inhabited α] (ls : List α) {i : Nat} (hi : i < ls.length) :
    ls.getD i default = ls[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem dcc_getD_set_self {α : Type} [Inhabited α] (ls : List α) {i : Nat} (v : α)
    (hi : i < ls.length) : (ls.set i v).getD i default = v := by
  rw [dcc_getD_eq _ (by simp [hi]), List.getElem_set_self]

private theorem dcc_getD_set_ne {α : Type} [Inhabited α] (ls : List α) {i j : Nat} (v : α)
    (hj : j < ls.length) (hne : j ≠ i) : (ls.set i v).getD j default = ls.getD j default := by
  rw [dcc_getD_eq _ (by simp [hj]), List.getElem_set_ne (Ne.symm hne), dcc_getD_eq _ hj]

private theorem dcc_nat_getD_eq (ls : List Nat) {i d : Nat} (hi : i < ls.length) :
    ls.getD i d = ls[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem dcc_wp_cmp_guard {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : Arg Val i64} {rc : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : Q (rc, ()) m)
    (hk : (op.evalBits a.val b.val, ()).fst = false → wp Γ Q X k m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl,
                          args := (a, b, ()) }
      fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (rs := [i64]) (Arg.imm rc, ())) k) m := by
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply vkSsi_wp_ret1; exact hFail
  · exact hk

/-! ## 3. `brep_vkssi_dcel_ray_climb_cw` Helpers & Tier-1 WP Proof (fn 23a) -/

private theorem vkSsi_rayFindSeedAux_some_mono (arcs : List VkSsiArcModel) (heCyc : List Nat)
    (c : Nat) {k s : Nat} (h : vkSsiRayFindSeedAux arcs heCyc c k = some s) :
    ∀ n, k ≤ n → vkSsiRayFindSeedAux arcs heCyc c n = some s := by
  intro n hle
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    by_cases hkm : k ≤ m
    · unfold vkSsiRayFindSeedAux; rw [ih hkm]
    · have hk : k = m + 1 := by omega
      subst hk; exact h

private theorem vkSsi_rayFindSeedAux_lt (arcs : List VkSsiArcModel) (heCyc : List Nat)
    (c : Nat) : ∀ k s, vkSsiRayFindSeedAux arcs heCyc c k = some s → s < k := by
  intro k; induction k with
  | zero => intro _ h; simp [vkSsiRayFindSeedAux] at h
  | succ m ih =>
    intro s h; unfold vkSsiRayFindSeedAux at h
    cases hm : vkSsiRayFindSeedAux arcs heCyc c m with
    | some s0 => rw [hm] at h; cases h; have := ih s hm; omega
    | none =>
      rw [hm] at h; dsimp only at h; split at h
      · cases h; omega
      · cases h

private theorem vkSsi_rayFindSeedAux_nonvert (arcs : List VkSsiArcModel) (heCyc : List Nat)
    (c : Nat) : ∀ k s, vkSsiRayFindSeedAux arcs heCyc c k = some s →
      (arcs.getD s default).uLoIdx < (arcs.getD s default).uHiIdx := by
  intro k; induction k with
  | zero => intro _ h; simp [vkSsiRayFindSeedAux] at h
  | succ m ih =>
    intro s h; unfold vkSsiRayFindSeedAux at h
    cases hm : vkSsiRayFindSeedAux arcs heCyc c m with
    | some s0 => rw [hm] at h; cases h; exact ih s hm
    | none =>
      rw [hm] at h; dsimp only at h; split at h
      · rename_i hc; cases h; exact hc.1
      · cases h

private theorem vkSsi_rayNextAboveAux_none_mono (arcs : List VkSsiArcModel) (slab curA minA : Nat)
    {k : Nat} (h : vkSsiRayNextAboveAux arcs slab curA minA k = none) :
    ∀ n, k ≤ n → vkSsiRayNextAboveAux arcs slab curA minA n = none := by
  intro n hle
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    by_cases hkm : k ≤ m
    · unfold vkSsiRayNextAboveAux; rw [ih hkm]
    · have hk : k = m + 1 := by omega
      subst hk; exact h

private theorem vkSsi_rayNextAboveAux_nonvert (arcs : List VkSsiArcModel) (slab curA minA : Nat) :
    ∀ k b, vkSsiRayNextAboveAux arcs slab curA minA k = some (some b) →
      (arcs.getD b default).uLoIdx < (arcs.getD b default).uHiIdx := by
  intro k; induction k with
  | zero => intro _ h; simp [vkSsiRayNextAboveAux] at h
  | succ m ih =>
    intro b h; unfold vkSsiRayNextAboveAux at h
    cases hm : vkSsiRayNextAboveAux arcs slab curA minA m with
    | none => rw [hm] at h; cases h
    | some bo =>
      rw [hm] at h; dsimp only at h
      split at h
      · rename_i hcr
        have hmNv : (arcs.getD m default).uLoIdx < (arcs.getD m default).uHiIdx := by omega
        split at h
        · cases h
        · rename_i bo' hnb
          split at h
          · cases h
          · cases h
            split at hnb
            · cases bo with
              | none => cases hnb; exact hmNv
              | some b0 =>
                dsimp only at hnb; split at hnb
                · cases hnb; exact hmNv
                · split at hnb
                  · cases hnb
                  · cases hnb; exact ih b hm
            · split at hnb
              · cases hnb
              · cases bo with
                | none => cases hnb
                | some b0 => cases hnb; exact ih b hm
      · cases bo with
        | none => cases h
        | some b0 => cases h; exact ih b hm

private theorem vkSsi_dcel_ule_t {a b : BitVec 64} (h : (CmpOp.ule.evalBits a b, ()).fst = true) :
    a.toNat ≤ b.toNat := by
  simp only [CmpOp.evalBits] at h
  have := BitVec.ule_iff_le.mp h; rwa [BitVec.le_def] at this

private theorem vkSsi_dcel_ule_f {a b : BitVec 64} (h : (CmpOp.ule.evalBits a b, ()).fst = false) :
    b.toNat < a.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (a ≤ b) := fun hle => by rw [BitVec.ule_iff_le.mpr hle] at h; cases h
  rw [BitVec.le_def] at h1; omega

private theorem vkSsi_ray_wp_slab_guard {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} (aPtr : BitVec 64) {aBv slabBv : BitVec 64} {arcs : List VkSsiArcModel}
    {F : Mem 64 → Prop} {kThen kElse : Expr Val Cont rs}
    (ha : aBv.toNat < arcs.length) (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hThen : (arcs[aBv.toNat]'ha).uLoIdx ≤ slabBv.toNat →
      slabBv.toNat < (arcs[aBv.toNat]'ha).uHiIdx → wp Γ Q X kThen m)
    (hElse : ¬ ((arcs[aBv.toNat]'ha).uLoIdx ≤ slabBv.toNat ∧
      slabBv.toNat < (arcs[aBv.toNat]'ha).uHiIdx) → wp Γ Q X kElse m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var aBv, Arg.imm 128, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) fun ulo =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                   args := (Arg.var ulo, Arg.var slabBv, ()) } fun b1 =>
       Expr.jnz (Arg.var b1.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var aBv, Arg.imm 128, ()) } fun q1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var aPtr, Arg.var q1.fst, ()) } fun q2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var q2.fst, Arg.imm 16, ()) } fun q3 =>
          Expr.load i64 (Arg.var q3.fst) fun uhi =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var slabBv, Arg.var uhi, ()) } fun b2 =>
          Expr.jnz (Arg.var b2.fst) kThen kElse)
         kElse) m := by
  have hRo := hRoA.2 aBv.toNat ha
  apply vkSsi_wp_load_arc_fld (off := 8#64) ha hRoA hEq hRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hLoLe
    have hlo : (arcs[aBv.toNat]'ha).uLoIdx ≤ slabBv.toNat := by
      have h := vkSsi_dcel_ule_t hLoLe; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRo.2.1] at h
    apply vkSsi_wp_load_arc_fld (off := 16#64) ha hRoA hEq hRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hSlLt
      have hhi : slabBv.toNat < (arcs[aBv.toNat]'ha).uHiIdx := by
        have h := dcc_ult_t hSlLt; dsimp only [Arg.val] at h
        rwa [vkSsi_bv64_ofNat_toNat hRo.2.2.1] at h
      exact hThen hlo hhi
    · intro hSlGe
      have hNotHi : ¬ slabBv.toNat < (arcs[aBv.toNat]'ha).uHiIdx := by
        have h := dcc_ult_f hSlGe; dsimp only [Arg.val] at h
        rw [vkSsi_bv64_ofNat_toNat hRo.2.2.1] at h; omega
      exact hElse fun ⟨_, h⟩ => hNotHi h
  · intro hLoGt
    have hNotLo : ¬ (arcs[aBv.toNat]'ha).uLoIdx ≤ slabBv.toNat := by
      have h := vkSsi_dcel_ule_f hLoGt; dsimp only [Arg.val] at h
      rw [vkSsi_bv64_ofNat_toNat hRo.2.1] at h; omega
    exact hElse fun ⟨h, _⟩ => hNotLo h

private theorem vkSsi_ray_wp_in_cyc {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (hcPtr : BitVec 64) {aBv cBv : BitVec 64} {heCyc : List Nat} {hCap : Nat}
    {F : Mem 64 → Prop} {kThen kElse : Expr Val Cont rs}
    (haMax : aBv.toNat < vkSsiMaxArcs) (ha2 : 2 * aBv.toNat + 1 < heCyc.length)
    (hm : (VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ F) m)
    (hThen : (heCyc.getD (2 * aBv.toNat) 0 = cBv.toNat ∨
      heCyc.getD (2 * aBv.toNat + 1) 0 = cBv.toNat) → wp Γ Q X kThen m)
    (hElse : ¬ (heCyc.getD (2 * aBv.toNat) 0 = cBv.toNat ∨
      heCyc.getD (2 * aBv.toNat + 1) 0 = cBv.toNat) → wp Γ Q X kElse m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var aBv, Arg.imm 2, ()) } fun e0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var e0.fst, Arg.imm 8, ()) } fun o0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hcPtr, Arg.var o0.fst, ()) } fun p0 =>
       Expr.load i64 (Arg.var p0.fst) fun v0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var v0, Arg.var cBv, ()) } fun b0 =>
       Expr.jnz (Arg.var b0.fst) kThen
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var aBv, Arg.imm 2, ()) } fun e1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var e1.fst, Arg.imm 1, ()) } fun e2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var e2.fst, Arg.imm 8, ()) } fun o1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hcPtr, Arg.var o1.fst, ()) } fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun v1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var v1, Arg.var cBv, ()) } fun b1 =>
          Expr.jnz (Arg.var b1.fst) kThen kElse)) m := by
  obtain ⟨hHf, hHb⟩ := vkSsi_dcel_mul2_toNat haMax
  have hB0 := (vkSsiU64CapArray_load (i := 2 * aBv.toNat) (by omega) hm).1
  have hB1 := (vkSsiU64CapArray_load (i := 2 * aBv.toNat + 1) (by omega) hm).1
  apply vkSsi_wp_mul64
  apply vkSsi_wp_load_u64cap_idx hcPtr (by dsimp only [Arg.val]; rw [hHf]; omega) hm
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro h0
    have hc0 : heCyc.getD (2 * aBv.toNat) 0 = cBv.toNat := by
      have h := congrArg BitVec.toNat (dcc_eq_t h0); dsimp only [Arg.val] at h
      rwa [hHf, vkSsi_bv64_ofNat_toNat hB0] at h
    exact hThen (Or.inl hc0)
  · intro h0Ne
    have hc0Ne : heCyc.getD (2 * aBv.toNat) 0 ≠ cBv.toNat := fun heq =>
      dcc_eq_f h0Ne (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq
                        rw [hHf, vkSsi_bv64_ofNat_toNat hB0, heq])
    apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    apply vkSsi_wp_load_u64cap_idx hcPtr (by dsimp only [Arg.val]; rw [hHb]; omega) hm
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h1
      have hc1 : heCyc.getD (2 * aBv.toNat + 1) 0 = cBv.toNat := by
        have h := congrArg BitVec.toNat (dcc_eq_t h1); dsimp only [Arg.val] at h
        rwa [hHb, vkSsi_bv64_ofNat_toNat hB1] at h
      exact hThen (Or.inr hc1)
    · intro h1Ne
      have hc1Ne : heCyc.getD (2 * aBv.toNat + 1) 0 ≠ cBv.toNat := fun heq =>
        dcc_eq_f h1Ne (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq
                          rw [hHb, vkSsi_bv64_ofNat_toNat hB1, heq])
      exact hElse (by rintro (h | h); exact hc0Ne h; exact hc1Ne h)

private theorem vkSsi_ray_ratLtB_of_eq1 {n1 n2 : Int} {d1 d2 : Nat} {ret : BitVec 64}
    (hIff : ret = 1#64 ↔ vkSsiRatLt n1 d1 n2 d2) (h1 : ret = 1#64) :
    vkSsiRatLtB n1 d1 n2 d2 = true := (vkSsiRatLtB_iff ..).mpr (hIff.mp h1)

private theorem vkSsi_ray_ratLtB_of_ne1 {n1 n2 : Int} {d1 d2 : Nat} {ret : BitVec 64}
    (hIff : ret = 1#64 ↔ vkSsiRatLt n1 d1 n2 d2) (hne : ret ≠ 1#64) :
    vkSsiRatLtB n1 d1 n2 d2 = false := by
  cases hb : vkSsiRatLtB n1 d1 n2 d2
  · rfl
  · exact absurd (hIff.mpr ((vkSsiRatLtB_iff ..).mp hb)) hne

private theorem vkSsi_ray_ratLtB_of_eq0 {n1 n2 : Int} {d1 d2 : Nat} {ret : BitVec 64}
    (hIff : ret = 1#64 ↔ vkSsiRatLt n1 d1 n2 d2) (h0 : ret = 0#64) :
    vkSsiRatLtB n1 d1 n2 d2 = false :=
  vkSsi_ray_ratLtB_of_ne1 hIff (by rw [h0]; decide)

private theorem vkSsi_ray_ratLtB_of_ne0 {n1 n2 : Int} {d1 d2 : Nat} {ret : BitVec 64}
    (hBin : ret = 0#64 ∨ ret = 1#64) (hIff : ret = 1#64 ↔ vkSsiRatLt n1 d1 n2 d2)
    (hne : ret ≠ 0#64) : vkSsiRatLtB n1 d1 n2 d2 = true := by
  rcases hBin with rfl | rfl
  · exact absurd rfl hne
  · exact vkSsi_ray_ratLtB_of_eq1 hIff rfl

private theorem vkSsi_ray_wp_min_tie {Γ : Env} {Q : Cont [i64]} {X : XPost} {m mR : Mem 64}
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (aPtr : BitVec 64) {a3Bv maBv mvnBv mvdBv : BitVec 64} {arcs : List VkSsiArcModel}
    {F : Mem 64 → Prop} {kPass : Expr Val Cont [i64]}
    (ha3 : a3Bv.toNat < arcs.length) (hma : maBv.toNat < arcs.length)
    (hMid3 : vkSsiCoordOk (arcs[a3Bv.toNat]'ha3).vMidNum ∧
      (arcs[a3Bv.toNat]'ha3).vMidDen ≤ vkSsiMaxCoordNat)
    (hMidM : vkSsiCoordOk (arcs[maBv.toNat]'hma).vMidNum ∧
      (arcs[maBv.toNat]'hma).vMidDen ≤ vkSsiMaxCoordNat)
    (hmvnEq : mvnBv = BitVec.ofInt 64 (arcs[maBv.toNat]'hma).vMidNum)
    (hmvdEq : mvdBv = BitVec.ofNat 64 (arcs[maBv.toNat]'hma).vMidDen)
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hErr : a3Bv.toNat ≠ maBv.toNat →
      vkSsiRatLtB (arcs[a3Bv.toNat]'ha3).vMidNum (arcs[a3Bv.toNat]'ha3).vMidDen
        (arcs[maBv.toNat]'hma).vMidNum (arcs[maBv.toNat]'hma).vMidDen = false →
      vkSsiRatLtB (arcs[maBv.toNat]'hma).vMidNum (arcs[maBv.toNat]'hma).vMidDen
        (arcs[a3Bv.toNat]'ha3).vMidNum (arcs[a3Bv.toNat]'ha3).vMidDen = false →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m)
    (hPass : ¬ (a3Bv.toNat ≠ maBv.toNat ∧
      !vkSsiRatLtB (arcs[a3Bv.toNat]'ha3).vMidNum (arcs[a3Bv.toNat]'ha3).vMidDen
        (arcs[maBv.toNat]'hma).vMidNum (arcs[maBv.toNat]'hma).vMidDen ∧
      !vkSsiRatLtB (arcs[maBv.toNat]'hma).vMidNum (arcs[maBv.toNat]'hma).vMidDen
        (arcs[a3Bv.toNat]'ha3).vMidNum (arcs[a3Bv.toNat]'ha3).vMidDen) →
      wp Γ Q X kPass m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var a3Bv, Arg.var maBv, ()) } fun bne =>
       Expr.jnz (Arg.var bne.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a3Bv, Arg.imm 128, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun p2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p2.fst, Arg.imm 104, ()) } fun p3 =>
          Expr.load i64 (Arg.var p3.fst) fun vn1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a3Bv, Arg.imm 128, ()) } fun q1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var aPtr, Arg.var q1.fst, ()) } fun q2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var q2.fst, Arg.imm 112, ()) } fun q3 =>
          Expr.load i64 (Arg.var q3.fst) fun vd1 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
            (Arg.var vn1, Arg.var vd1, Arg.var mvnBv, Arg.var mvdBv, ()) fun r1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var r1.fst, Arg.imm 0, ()) } fun br1 =>
          Expr.jnz (Arg.var br1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a3Bv, Arg.imm 128, ()) } fun r1p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var r1p.fst, ()) } fun r2p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var r2p.fst, Arg.imm 104, ()) } fun r3p =>
             Expr.load i64 (Arg.var r3p.fst) fun vn2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a3Bv, Arg.imm 128, ()) } fun s1p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var s1p.fst, ()) } fun s2p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var s2p.fst, Arg.imm 112, ()) } fun s3p =>
             Expr.load i64 (Arg.var s3p.fst) fun vd2 =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
               (Arg.var mvnBv, Arg.var mvdBv, Arg.var vn2, Arg.var vd2, ()) fun r2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var r2.fst, Arg.imm 0, ()) } fun br2 =>
             Expr.jnz (Arg.var br2.fst)
               (Expr.ret (rs := [i64]) (Arg.imm 0xFFFFFFFFFFFFFFFF, ())) kPass)
            kPass)
         kPass) m := by
  have hRo3 := hRoA.2 a3Bv.toNat ha3
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hNeMin
    have hneM : a3Bv.toNat ≠ maBv.toNat := fun heq =>
      dcc_ne_t hNeMin (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact heq)
    apply vkSsi_wp_load_arc_fld (off := 104#64) ha3 hRoA hEq
      hRo3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_load_arc_fld (off := 112#64) ha3 hRoA hEq
      hRo3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hmvnEq, hmvdEq]
    apply vkSsi_wp_call_rat_lt_exact hRat hMid3.1 hMid3.2 hMidM.1 hMidM.2
    intro r1 hR1Bin hR1Iff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hR1Z
      have hNot1 := vkSsi_ray_ratLtB_of_eq0 hR1Iff
        (by have h := dcc_eq_t hR1Z; dsimp only [Arg.val] at h; exact h)
      apply vkSsi_wp_load_arc_fld (off := 104#64) ha3 hRoA hEq
        hRo3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_load_arc_fld (off := 112#64) ha3 hRoA hEq
        hRo3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply vkSsi_wp_call_rat_lt_exact hRat hMidM.1 hMidM.2 hMid3.1 hMid3.2
      intro r2 hR2Bin hR2Iff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hR2Z
        have hNot2 := vkSsi_ray_ratLtB_of_eq0 hR2Iff
          (by have h := dcc_eq_t hR2Z; dsimp only [Arg.val] at h; exact h)
        apply vkSsi_wp_ret1; exact hErr hneM hNot1 hNot2
      · intro hR2Ne0
        have hT2 := vkSsi_ray_ratLtB_of_ne0 hR2Bin hR2Iff
          (by have h := dcc_eq_f hR2Ne0; dsimp only [Arg.val] at h; exact h)
        exact hPass (by simp [hT2])
    · intro hR1Ne0
      have hT1 := vkSsi_ray_ratLtB_of_ne0 hR1Bin hR1Iff
        (by have h := dcc_eq_f hR1Ne0; dsimp only [Arg.val] at h; exact h)
      exact hPass (by simp [hT1])
  · intro hEqMin
    have heqM : a3Bv.toNat = maBv.toNat := by
      have h := congrArg BitVec.toNat (dcc_ne_f hEqMin); dsimp only [Arg.val] at h; exact h
    exact hPass (by simp [heqM])

private theorem vkSsi_ray_load_vnum {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} (aPtr : BitVec 64) {iBv : BitVec 64} {arcs : List VkSsiArcModel}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < arcs.length) (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (arcs[iBv.toNat]'hi).vMidNum)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 128, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 104, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m :=
  vkSsi_wp_load_arc_fld (off := 104#64) hi hRoA hEq
    (hRoA.2 iBv.toNat hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk

private theorem vkSsi_ray_load_vden {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} (aPtr : BitVec 64) {iBv : BitVec 64} {arcs : List VkSsiArcModel}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hi : iBv.toNat < arcs.length) (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (arcs[iBv.toNat]'hi).vMidDen)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 128, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 112, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m :=
  vkSsi_wp_load_arc_fld (off := 112#64) hi hRoA hEq
    (hRoA.2 iBv.toNat hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk

private def vkSsiRayNextBest (arcs : List VkSsiArcModel) (curA a : Nat) (bestOpt : Option Nat) :
    Option (Option Nat) :=
  let arc := arcs.getD a default; let ac := arcs.getD curA default
  if vkSsiRatLtB ac.vMidNum ac.vMidDen arc.vMidNum arc.vMidDen then
    match bestOpt with
    | none => some (some a)
    | some bA =>
      let ab := arcs.getD bA default
      if vkSsiRatLtB arc.vMidNum arc.vMidDen ab.vMidNum ab.vMidDen then some (some a)
      else if !vkSsiRatLtB ab.vMidNum ab.vMidDen arc.vMidNum arc.vMidDen then none
      else some (some bA)
  else
    if a ≠ curA ∧ !vkSsiRatLtB arc.vMidNum arc.vMidDen ac.vMidNum ac.vMidDen then none
    else some bestOpt

private theorem vkSsi_ray_wp_l2_update {Γ : Env} {Q : Cont [i64]} {X : XPost} {m mR : Mem 64}
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec) (aPtr : BitVec 64)
    {a2Bv caBv cvnBv cvdBv maBv mvnBv mvdBv : BitVec 64} {slab c sd : Nat}
    {arcs : List VkSsiArcModel} {heCyc : List Nat} {F : Mem 64 → Prop}
    {J2 : Cont [i64, i64, i64, i64, i64, i64]}
    (ha2 : a2Bv.toNat < arcs.length) (hca2 : caBv.toNat < arcs.length)
    (hma2 : maBv.toNat < arcs.length)
    (hcaEq2 : caBv.toNat = (vkSsiRayExtremesAux arcs heCyc slab c a2Bv.toNat sd sd).1)
    (hmaEq2 : maBv.toNat = (vkSsiRayExtremesAux arcs heCyc slab c a2Bv.toNat sd sd).2)
    (hCond2 : (arcs[a2Bv.toNat]'ha2).uLoIdx ≤ slab ∧ slab < (arcs[a2Bv.toNat]'ha2).uHiIdx ∧
      (heCyc.getD (2 * a2Bv.toNat) 0 = c ∨ heCyc.getD (2 * a2Bv.toNat + 1) 0 = c))
    (hMid2 : vkSsiCoordOk (arcs[a2Bv.toNat]'ha2).vMidNum ∧
      (arcs[a2Bv.toNat]'ha2).vMidDen ≤ vkSsiMaxCoordNat)
    (hMidCa : vkSsiCoordOk (arcs[caBv.toNat]'hca2).vMidNum ∧
      (arcs[caBv.toNat]'hca2).vMidDen ≤ vkSsiMaxCoordNat)
    (hMidMa : vkSsiCoordOk (arcs[maBv.toNat]'hma2).vMidNum ∧
      (arcs[maBv.toNat]'hma2).vMidDen ≤ vkSsiMaxCoordNat)
    (hcaNv2 : (arcs[caBv.toNat]'hca2).uLoIdx < (arcs[caBv.toNat]'hca2).uHiIdx)
    (hmaNv2 : (arcs[maBv.toNat]'hma2).uLoIdx < (arcs[maBv.toNat]'hma2).uHiIdx)
    (hcvnEq : cvnBv = BitVec.ofInt 64 (arcs[caBv.toNat]'hca2).vMidNum)
    (hcvdEq : cvdBv = BitVec.ofNat 64 (arcs[caBv.toNat]'hca2).vMidDen)
    (hmvnEq : mvnBv = BitVec.ofInt 64 (arcs[maBv.toNat]'hma2).vMidNum)
    (hmvdEq : mvdBv = BitVec.ofNat 64 (arcs[maBv.toNat]'hma2).vMidDen)
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hJ2 : ∀ ca' cvn' cvd' ma' mvn' mvd' : BitVec 64,
      let p := vkSsiRayExtremesAux arcs heCyc slab c (a2Bv.toNat + 1) sd sd
      (∃ (hca : ca'.toNat < arcs.length) (hma : ma'.toNat < arcs.length),
        ca'.toNat = p.1 ∧ ma'.toNat = p.2 ∧
        (arcs[ca'.toNat]'hca).uLoIdx < (arcs[ca'.toNat]'hca).uHiIdx ∧
        (arcs[ma'.toNat]'hma).uLoIdx < (arcs[ma'.toNat]'hma).uHiIdx ∧
        cvn' = BitVec.ofInt 64 (arcs[ca'.toNat]'hca).vMidNum ∧
        cvd' = BitVec.ofNat 64 (arcs[ca'.toNat]'hca).vMidDen ∧
        mvn' = BitVec.ofInt 64 (arcs[ma'.toNat]'hma).vMidNum ∧
        mvd' = BitVec.ofNat 64 (arcs[ma'.toNat]'hma).vMidDen) →
      wp Γ Q X (Expr.jump J2 (Arg.var ca', Arg.var cvn', Arg.var cvd',
        Arg.var ma', Arg.var mvn', Arg.var mvd', ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64]])
        (fun _ => Blocks.cons (fun c =>
          Expr.group (sig := [[i64, i64, i64]])
            (fun _ => Blocks.cons (fun l =>
              Expr.jump J2 (Arg.var c.fst, Arg.var c.snd.fst, Arg.var c.snd.snd.fst,
                Arg.var l.fst, Arg.var l.snd.fst, Arg.var l.snd.snd.fst, ())) Blocks.nil)
            (fun Jl =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a2Bv, Arg.imm 128, ()) } fun p1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun b1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var b1.fst, Arg.imm 104, ()) } fun f1 =>
              Expr.load i64 (Arg.var f1.fst) fun vn1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a2Bv, Arg.imm 128, ()) } fun p2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var aPtr, Arg.var p2.fst, ()) } fun b2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var b2.fst, Arg.imm 112, ()) } fun f2 =>
              Expr.load i64 (Arg.var f2.fst) fun vd1 =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
                (Arg.var vn1, Arg.var vd1, Arg.var mvnBv, Arg.var mvdBv, ()) fun r =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var r.fst, Arg.imm 1, ()) } fun b =>
              Expr.jnz (Arg.var b.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var a2Bv, Arg.imm 128, ()) } fun q1 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var aPtr, Arg.var q1.fst, ()) } fun c1 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var c1.fst, Arg.imm 104, ()) } fun g1 =>
                 Expr.load i64 (Arg.var g1.fst) fun vn2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var a2Bv, Arg.imm 128, ()) } fun q2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var aPtr, Arg.var q2.fst, ()) } fun c2 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var c2.fst, Arg.imm 112, ()) } fun g2 =>
                 Expr.load i64 (Arg.var g2.fst) fun vd2 =>
                 Expr.jump Jl.1 (Arg.var a2Bv, Arg.var vn2, Arg.var vd2, ()))
                (Expr.jump Jl.1 (Arg.var maBv, Arg.var mvnBv, Arg.var mvdBv, ())))) Blocks.nil)
        (fun Jh =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a2Bv, Arg.imm 128, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun b1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b1.fst, Arg.imm 104, ()) } fun f1 =>
          Expr.load i64 (Arg.var f1.fst) fun vn1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a2Bv, Arg.imm 128, ()) } fun p2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var aPtr, Arg.var p2.fst, ()) } fun b2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b2.fst, Arg.imm 112, ()) } fun f2 =>
          Expr.load i64 (Arg.var f2.fst) fun vd1 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
            (Arg.var cvnBv, Arg.var cvdBv, Arg.var vn1, Arg.var vd1, ()) fun r =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var r.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a2Bv, Arg.imm 128, ()) } fun q1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var q1.fst, ()) } fun c1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c1.fst, Arg.imm 104, ()) } fun g1 =>
             Expr.load i64 (Arg.var g1.fst) fun vn2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a2Bv, Arg.imm 128, ()) } fun q2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var q2.fst, ()) } fun c2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c2.fst, Arg.imm 112, ()) } fun g2 =>
             Expr.load i64 (Arg.var g2.fst) fun vd2 =>
             Expr.jump Jh.1 (Arg.var a2Bv, Arg.var vn2, Arg.var vd2, ()))
            (Expr.jump Jh.1 (Arg.var caBv, Arg.var cvnBv, Arg.var cvdBv, ())))) m := by
  have hNv2 : (arcs[a2Bv.toNat]'ha2).uLoIdx < (arcs[a2Bv.toNat]'ha2).uHiIdx := by omega
  apply wp_join_group (ts := [i64, i64, i64]) (P := fun (ca1, cvn1, cvd1, ()) ml =>
    ml = m ∧ let p := vkSsiRayExtremesAux arcs heCyc slab c (a2Bv.toNat + 1) sd sd
    ∃ hca1 : ca1.toNat < arcs.length, ca1.toNat = p.1 ∧
      (arcs[ca1.toNat]'hca1).uLoIdx < (arcs[ca1.toNat]'hca1).uHiIdx ∧
      cvn1 = BitVec.ofInt 64 (arcs[ca1.toNat]'hca1).vMidNum ∧
      cvd1 = BitVec.ofNat 64 (arcs[ca1.toNat]'hca1).vMidDen)
  · rintro _ ⟨ca1, cvn1, cvd1, ⟨⟩⟩ m ⟨rfl, hca1, hca1Eq, hca1Nv, hcvn1, hcvd1⟩
    apply vkSsi_wp_blk
    apply wp_join_group (ts := [i64, i64, i64]) (P := fun (ma1, mvn1, mvd1, ()) ml =>
      ml = m ∧ let p := vkSsiRayExtremesAux arcs heCyc slab c (a2Bv.toNat + 1) sd sd
      ∃ hma1 : ma1.toNat < arcs.length, ma1.toNat = p.2 ∧
        (arcs[ma1.toNat]'hma1).uLoIdx < (arcs[ma1.toNat]'hma1).uHiIdx ∧
        mvn1 = BitVec.ofInt 64 (arcs[ma1.toNat]'hma1).vMidNum ∧
        mvd1 = BitVec.ofNat 64 (arcs[ma1.toNat]'hma1).vMidDen)
    · rintro _ ⟨ma1, mvn1, mvd1, ⟨⟩⟩ m ⟨rfl, hma1, hma1Eq, hma1Nv, hmvn1, hmvd1⟩
      apply vkSsi_wp_blk
      exact hJ2 ca1 cvn1 cvd1 ma1 mvn1 mvd1
        ⟨hca1, hma1, hca1Eq, hma1Eq, hca1Nv, hma1Nv, hcvn1, hcvd1, hmvn1, hmvd1⟩
    · intro Jl hJl
      apply vkSsi_ray_load_vnum aPtr ha2 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha2 hRoA hEq
      rw [hmvnEq, hmvdEq]
      apply vkSsi_wp_call_rat_lt_exact hRat hMid2.1 hMid2.2 hMidMa.1 hMidMa.2
      intro _ _ hRatLIff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hL1
        have hbT := vkSsi_ray_ratLtB_of_eq1 hRatLIff
          (by have h := dcc_eq_t hL1; dsimp only [Arg.val] at h; exact h)
        apply vkSsi_ray_load_vnum aPtr ha2 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha2 hRoA hEq
        apply vkSsi_wp_jump; refine hJl _ m ⟨rfl, ha2, ?_, hNv2, rfl, rfl⟩
        unfold vkSsiRayExtremesAux; dsimp only; rw [dcc_getD_eq arcs ha2]
        simp only [hCond2]; rw [← hmaEq2, dcc_getD_eq arcs hma2]; simp [hbT]
      · intro hL0
        have hbF := vkSsi_ray_ratLtB_of_ne1 hRatLIff
          (by have h := dcc_eq_f hL0; dsimp only [Arg.val] at h; exact h)
        apply vkSsi_wp_jump; refine hJl _ m ⟨rfl, hma2, ?_, hmaNv2, rfl, rfl⟩
        unfold vkSsiRayExtremesAux; dsimp only; rw [dcc_getD_eq arcs ha2]
        simp only [hCond2]; rw [← hmaEq2, dcc_getD_eq arcs hma2]; simp [hbF]
  · intro Jh hJh
    apply vkSsi_ray_load_vnum aPtr ha2 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha2 hRoA hEq
    rw [hcvnEq, hcvdEq]
    apply vkSsi_wp_call_rat_lt_exact hRat hMidCa.1 hMidCa.2 hMid2.1 hMid2.2
    intro _ _ hRatHIff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hH1
      have hbT := vkSsi_ray_ratLtB_of_eq1 hRatHIff
        (by have h := dcc_eq_t hH1; dsimp only [Arg.val] at h; exact h)
      apply vkSsi_ray_load_vnum aPtr ha2 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha2 hRoA hEq
      apply vkSsi_wp_jump; refine hJh _ m ⟨rfl, ha2, ?_, hNv2, rfl, rfl⟩
      unfold vkSsiRayExtremesAux; dsimp only; rw [dcc_getD_eq arcs ha2]
      simp only [hCond2]; rw [← hcaEq2, dcc_getD_eq arcs hca2]; simp [hbT]
    · intro hH0
      have hbF := vkSsi_ray_ratLtB_of_ne1 hRatHIff
        (by have h := dcc_eq_f hH0; dsimp only [Arg.val] at h; exact h)
      apply vkSsi_wp_jump; refine hJh _ m ⟨rfl, hca2, ?_, hcaNv2, rfl, rfl⟩
      unfold vkSsiRayExtremesAux; dsimp only; rw [dcc_getD_eq arcs ha2]
      simp only [hCond2]; rw [← hcaEq2, dcc_getD_eq arcs hca2]; simp [hbF]

private theorem vkSsi_ray_wp_l3a_step {Γ : Env} {Q : Cont [i64]} {X : XPost} {m mR : Mem 64}
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec) (aPtr : BitVec 64)
    {gtCur a3Bv baBv ca3Bv : BitVec 64} {slab ma : Nat}
    {arcs : List VkSsiArcModel} {F : Mem 64 → Prop} {Jnb : Cont [i64]}
    (hNaTo : (BitVec.ofNat 64 arcs.length).toNat = arcs.length)
    (ha3 : a3Bv.toNat < arcs.length) (hca3 : ca3Bv.toNat < arcs.length)
    (hMid3 : vkSsiCoordOk (arcs[a3Bv.toNat]'ha3).vMidNum ∧
      (arcs[a3Bv.toNat]'ha3).vMidDen ≤ vkSsiMaxCoordNat)
    (hMidCa : vkSsiCoordOk (arcs[ca3Bv.toNat]'hca3).vMidNum ∧
      (arcs[ca3Bv.toNat]'hca3).vMidDen ≤ vkSsiMaxCoordNat)
    (hArcMidOk : ∀ (i : Nat) (hi : i < arcs.length),
      (arcs[i]'hi).uLoIdx < (arcs[i]'hi).uHiIdx →
      vkSsiCoordOk (arcs[i]'hi).vMidNum ∧ (arcs[i]'hi).vMidDen ≤ vkSsiMaxCoordNat)
    (hGtIff : gtCur = 1#64 ↔
      vkSsiRatLt (arcs[ca3Bv.toNat]'hca3).vMidNum (arcs[ca3Bv.toNat]'hca3).vMidDen
        (arcs[a3Bv.toNat]'ha3).vMidNum (arcs[a3Bv.toNat]'ha3).vMidDen)
    (hBaInv : (baBv.toNat = arcs.length ∧
      vkSsiRayNextAboveAux arcs slab ca3Bv.toNat ma a3Bv.toNat = some none) ∨
      (baBv.toNat < arcs.length ∧
      vkSsiRayNextAboveAux arcs slab ca3Bv.toNat ma a3Bv.toNat = some (some baBv.toNat)))
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hErr : vkSsiRayNextBest arcs ca3Bv.toNat a3Bv.toNat
      (if baBv.toNat = arcs.length then none else some baBv.toNat) = none →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m)
    (hJnb : ∀ ba1 : BitVec 64,
      let nb := vkSsiRayNextBest arcs ca3Bv.toNat a3Bv.toNat
        (if baBv.toNat = arcs.length then none else some baBv.toNat)
      ((ba1.toNat = arcs.length ∧ nb = some none) ∨
       (ba1.toNat < arcs.length ∧ nb = some (some ba1.toNat))) →
      wp Γ Q X (Expr.jump Jnb (Arg.var ba1, ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var gtCur, Arg.imm 1, ()) } fun bg =>
       Expr.jnz (Arg.var bg.fst)
         (Expr.group (sig := [[i64]])
           (fun _ => Blocks.cons (fun r => Expr.jump Jnb (Arg.var r.fst, ())) Blocks.nil)
           (fun Jgt =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var baBv, Arg.var (BitVec.ofNat 64 arcs.length), ()) }
               fun b0 =>
             Expr.jnz (Arg.var b0.fst) (Expr.jump Jgt.1 (Arg.var a3Bv, ()))
               (Expr.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun r => Expr.jump Jgt.1 (Arg.var r.fst, ())) Blocks.nil)
                 (fun Jlt =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var a3Bv, Arg.imm 128, ()) } fun p1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun b1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var b1.fst, Arg.imm 104, ()) } fun f1 =>
                   Expr.load i64 (Arg.var f1.fst) fun an =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var a3Bv, Arg.imm 128, ()) } fun p2 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var aPtr, Arg.var p2.fst, ()) } fun b2 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var b2.fst, Arg.imm 112, ()) } fun f2 =>
                   Expr.load i64 (Arg.var f2.fst) fun ad =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var baBv, Arg.imm 128, ()) } fun p3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var aPtr, Arg.var p3.fst, ()) } fun b3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var b3.fst, Arg.imm 104, ()) } fun f3 =>
                   Expr.load i64 (Arg.var f3.fst) fun bn =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var baBv, Arg.imm 128, ()) } fun p4 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var aPtr, Arg.var p4.fst, ()) } fun b4 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var b4.fst, Arg.imm 112, ()) } fun f4 =>
                   Expr.load i64 (Arg.var f4.fst) fun bd =>
                   Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
                     (Arg.var an, Arg.var ad, Arg.var bn, Arg.var bd, ()) fun r1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                               args := (Arg.var r1.fst, Arg.imm 1, ()) } fun br1 =>
                   Expr.jnz (Arg.var br1.fst) (Expr.jump Jlt.1 (Arg.var a3Bv, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var baBv, Arg.imm 128, ()) } fun q1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var aPtr, Arg.var q1.fst, ()) } fun c1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var c1.fst, Arg.imm 104, ()) } fun g1 =>
                      Expr.load i64 (Arg.var g1.fst) fun bn2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var baBv, Arg.imm 128, ()) } fun q2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var aPtr, Arg.var q2.fst, ()) } fun c2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var c2.fst, Arg.imm 112, ()) } fun g2 =>
                      Expr.load i64 (Arg.var g2.fst) fun bd2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var a3Bv, Arg.imm 128, ()) } fun q3 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var aPtr, Arg.var q3.fst, ()) } fun c3 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var c3.fst, Arg.imm 104, ()) } fun g3 =>
                      Expr.load i64 (Arg.var g3.fst) fun an2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var a3Bv, Arg.imm 128, ()) } fun q4 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var aPtr, Arg.var q4.fst, ()) } fun c4 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var c4.fst, Arg.imm 112, ()) } fun g4 =>
                      Expr.load i64 (Arg.var g4.fst) fun ad2 =>
                      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
                        (Arg.var bn2, Arg.var bd2, Arg.var an2, Arg.var ad2, ()) fun r2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                  args := (Arg.var r2.fst, Arg.imm 0, ()) } fun br2 =>
                      Expr.jnz (Arg.var br2.fst)
                        (Expr.ret (rs := [i64]) (Arg.imm 0xFFFFFFFFFFFFFFFF, ()))
                        (Expr.jump Jlt.1 (Arg.var baBv, ())))))))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                      args := (Arg.var a3Bv, Arg.var ca3Bv, ()) } fun bne =>
          Expr.jnz (Arg.var bne.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a3Bv, Arg.imm 128, ()) } fun s1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var s1.fst, ()) } fun d1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var d1.fst, Arg.imm 104, ()) } fun h1 =>
             Expr.load i64 (Arg.var h1.fst) fun an3 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a3Bv, Arg.imm 128, ()) } fun s2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var s2.fst, ()) } fun d2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var d2.fst, Arg.imm 112, ()) } fun h2 =>
             Expr.load i64 (Arg.var h2.fst) fun ad3 =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
               (Arg.var an3, Arg.var ad3,
                Arg.var (BitVec.ofInt 64 (arcs[ca3Bv.toNat]'hca3).vMidNum),
                Arg.var (BitVec.ofNat 64 (arcs[ca3Bv.toNat]'hca3).vMidDen), ()) fun rc =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var rc.fst, Arg.imm 0, ()) } fun brc =>
             Expr.jnz (Arg.var brc.fst)
               (Expr.ret (rs := [i64]) (Arg.imm 0xFFFFFFFFFFFFFFFF, ()))
               (Expr.jump Jnb (Arg.var baBv, ())))
            (Expr.jump Jnb (Arg.var baBv, ())))) m := by
  let bestOpt : Option Nat := if baBv.toNat = arcs.length then none else some baBv.toNat
  let nb := vkSsiRayNextBest arcs ca3Bv.toNat a3Bv.toNat bestOpt
  let P : Tup Val [i64] → Mem 64 → Prop := fun (ba1, ()) ml => ml = m ∧
    ((ba1.toNat = arcs.length ∧ nb = some none) ∨
     (ba1.toNat < arcs.length ∧ nb = some (some ba1.toNat)))
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hGt1
    have hGtT := vkSsi_ray_ratLtB_of_eq1 hGtIff
      (by have h := dcc_eq_t hGt1; dsimp only [Arg.val] at h; exact h)
    apply wp_join_group (ts := [i64]) (P := P)
    · rintro _ ⟨ba1, ⟨⟩⟩ m ⟨rfl, h⟩; apply vkSsi_wp_blk; exact hJnb ba1 h
    · intro Jgt hJgt; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hBaNa
        have hbaEq : baBv.toNat = arcs.length := by
          have h := congrArg BitVec.toNat (dcc_eq_t hBaNa); dsimp only [Arg.val] at h
          rwa [hNaTo] at h
        apply vkSsi_wp_jump; refine hJgt (a3Bv, ()) m ⟨rfl, Or.inr ⟨ha3, ?_⟩⟩
        dsimp only [nb, vkSsiRayNextBest, bestOpt]
        rw [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hca3, hGtT]; simp only [hbaEq, ↓reduceIte]
      · intro hBaNe
        have hbaLt : baBv.toNat < arcs.length :=
          hBaInv.elim (fun ⟨hEq, _⟩ => absurd (by
            dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; rw [hEq, hNaTo])
            (dcc_eq_f hBaNe)) (fun h => h.1)
        have hBaSome : vkSsiRayNextAboveAux arcs slab ca3Bv.toNat ma a3Bv.toNat =
            some (some baBv.toNat) := hBaInv.elim (fun h => by omega) (fun h => h.2)
        have hBaNv3 : (arcs[baBv.toNat]'hbaLt).uLoIdx < (arcs[baBv.toNat]'hbaLt).uHiIdx := by
          have := vkSsi_rayNextAboveAux_nonvert arcs slab ca3Bv.toNat ma a3Bv.toNat baBv.toNat
            hBaSome
          rwa [dcc_getD_eq arcs hbaLt] at this
        have hMidBa := hArcMidOk baBv.toNat hbaLt hBaNv3
        have hBestSome : bestOpt = some baBv.toNat := by
          dsimp only [bestOpt]; simp [show baBv.toNat ≠ arcs.length by omega]
        apply wp_join_group (ts := [i64]) (P := P)
        · rintro _ ⟨ba1, ⟨⟩⟩ m h; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJgt (ba1, ()) m h
        · intro Jlt hJlt
          apply vkSsi_ray_load_vnum aPtr ha3 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha3 hRoA hEq
          apply vkSsi_ray_load_vnum aPtr hbaLt hRoA hEq
          apply vkSsi_ray_load_vden aPtr hbaLt hRoA hEq
          apply vkSsi_wp_call_rat_lt_exact hRat hMid3.1 hMid3.2 hMidBa.1 hMidBa.2
          intro _ _ hRb1Iff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hRb11
            have hT := vkSsi_ray_ratLtB_of_eq1 hRb1Iff
              (by have h := dcc_eq_t hRb11; dsimp only [Arg.val] at h; exact h)
            apply vkSsi_wp_jump; refine hJlt (a3Bv, ()) m ⟨rfl, Or.inr ⟨ha3, ?_⟩⟩
            dsimp only [nb]; rw [hBestSome]; dsimp only [vkSsiRayNextBest]
            rw [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hca3, dcc_getD_eq arcs hbaLt]
            simp [hGtT, hT]
          · intro hRb10
            have hF := vkSsi_ray_ratLtB_of_ne1 hRb1Iff
              (by have h := dcc_eq_f hRb10; dsimp only [Arg.val] at h; exact h)
            apply vkSsi_ray_load_vnum aPtr hbaLt hRoA hEq
            apply vkSsi_ray_load_vden aPtr hbaLt hRoA hEq
            apply vkSsi_ray_load_vnum aPtr ha3 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha3 hRoA hEq
            apply vkSsi_wp_call_rat_lt_exact hRat hMidBa.1 hMidBa.2 hMid3.1 hMid3.2
            intro _ hRb2Bin hRb2Iff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hRb2Z
              have hF2 := vkSsi_ray_ratLtB_of_eq0 hRb2Iff
                (by have h := dcc_eq_t hRb2Z; dsimp only [Arg.val] at h; exact h)
              apply vkSsi_wp_ret1; apply hErr
              change vkSsiRayNextBest arcs ca3Bv.toNat a3Bv.toNat bestOpt = none
              rw [hBestSome]; dsimp only [vkSsiRayNextBest]
              rw [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hca3, dcc_getD_eq arcs hbaLt]
              simp [hGtT, hF, hF2]
            · intro hRb2Ne0
              have hT2 := vkSsi_ray_ratLtB_of_ne0 hRb2Bin hRb2Iff
                (by have h := dcc_eq_f hRb2Ne0; dsimp only [Arg.val] at h; exact h)
              apply vkSsi_wp_jump; refine hJlt (baBv, ()) m ⟨rfl, Or.inr ⟨hbaLt, ?_⟩⟩
              dsimp only [nb]; rw [hBestSome]; dsimp only [vkSsiRayNextBest]
              rw [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hca3, dcc_getD_eq arcs hbaLt]
              simp [hGtT, hF, hT2]
  · intro hGt0
    have hGtF := vkSsi_ray_ratLtB_of_ne1 hGtIff
      (by have h := dcc_eq_f hGt0; dsimp only [Arg.val] at h; exact h)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hNeCur
      have hneC : a3Bv.toNat ≠ ca3Bv.toNat := fun heq => dcc_ne_t hNeCur
        (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; exact heq)
      apply vkSsi_ray_load_vnum aPtr ha3 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha3 hRoA hEq
      apply vkSsi_wp_call_rat_lt_exact hRat hMid3.1 hMid3.2 hMidCa.1 hMidCa.2
      intro _ hRcBin hRcIff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hRcZ
        have hFc := vkSsi_ray_ratLtB_of_eq0 hRcIff
          (by have h := dcc_eq_t hRcZ; dsimp only [Arg.val] at h; exact h)
        apply vkSsi_wp_ret1; apply hErr; dsimp only [nb, vkSsiRayNextBest]
        rw [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hca3]; simp [hGtF, hneC, hFc]
      · intro hRcNe0
        have hTc := vkSsi_ray_ratLtB_of_ne0 hRcBin hRcIff
          (by have h := dcc_eq_f hRcNe0; dsimp only [Arg.val] at h; exact h)
        refine hJnb baBv ?_; dsimp only [nb, vkSsiRayNextBest, bestOpt]
        rw [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hca3, hGtF, hTc]
        rcases hBaInv with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; exact ⟨h1, by simp [h1]⟩
        · right; exact ⟨h1, by simp [show baBv.toNat ≠ arcs.length by omega]⟩
    · intro hEqCur
      have heqC : a3Bv.toNat = ca3Bv.toNat := by
        have h := congrArg BitVec.toNat (dcc_ne_f hEqCur); dsimp only [Arg.val] at h; exact h
      refine hJnb baBv ?_; dsimp only [nb, vkSsiRayNextBest, bestOpt]
      rw [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hca3, hGtF]
      rcases hBaInv with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; exact ⟨h1, by simp [heqC, h1]⟩
      · right; exact ⟨h1, by simp [heqC, show baBv.toNat ≠ arcs.length by omega]⟩

private theorem vkSsi_ray_wp_l3b_update {Γ : Env} {Q : Cont [i64]} {X : XPost} {m mR : Mem 64}
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec) (aPtr : BitVec 64)
    {a4Bv ctBv tvnBv tvdBv : BitVec 64} {slab cUp initA : Nat}
    {arcs : List VkSsiArcModel} {heCyc : List Nat} {F : Mem 64 → Prop}
    {J3b : Cont [i64, i64, i64]}
    (ha4 : a4Bv.toNat < arcs.length) (hct : ctBv.toNat < arcs.length)
    (hctEq : ctBv.toNat = vkSsiRayTopOfCycAux arcs heCyc slab cUp initA a4Bv.toNat)
    (hCond4 : (arcs[a4Bv.toNat]'ha4).uLoIdx ≤ slab ∧ slab < (arcs[a4Bv.toNat]'ha4).uHiIdx ∧
      (heCyc.getD (2 * a4Bv.toNat) 0 = cUp ∨ heCyc.getD (2 * a4Bv.toNat + 1) 0 = cUp))
    (hMid4 : vkSsiCoordOk (arcs[a4Bv.toNat]'ha4).vMidNum ∧
      (arcs[a4Bv.toNat]'ha4).vMidDen ≤ vkSsiMaxCoordNat)
    (hMidCt : vkSsiCoordOk (arcs[ctBv.toNat]'hct).vMidNum ∧
      (arcs[ctBv.toNat]'hct).vMidDen ≤ vkSsiMaxCoordNat)
    (hctNv : (arcs[ctBv.toNat]'hct).uLoIdx < (arcs[ctBv.toNat]'hct).uHiIdx)
    (htvnEq : tvnBv = BitVec.ofInt 64 (arcs[ctBv.toNat]'hct).vMidNum)
    (htvdEq : tvdBv = BitVec.ofNat 64 (arcs[ctBv.toNat]'hct).vMidDen)
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hJ3b : ∀ ct' tvn' tvd' : BitVec 64,
      (∃ hct' : ct'.toNat < arcs.length,
        ct'.toNat = vkSsiRayTopOfCycAux arcs heCyc slab cUp initA (a4Bv.toNat + 1) ∧
        (arcs[ct'.toNat]'hct').uLoIdx < (arcs[ct'.toNat]'hct').uHiIdx ∧
        tvn' = BitVec.ofInt 64 (arcs[ct'.toNat]'hct').vMidNum ∧
        tvd' = BitVec.ofNat 64 (arcs[ct'.toNat]'hct').vMidDen) →
      wp Γ Q X (Expr.jump J3b (Arg.var ct', Arg.var tvn', Arg.var tvd', ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64]])
        (fun _ => Blocks.cons (fun r =>
          Expr.jump J3b (Arg.var r.fst, Arg.var r.snd.fst, Arg.var r.snd.snd.fst, ())) Blocks.nil)
        (fun Jt =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a4Bv, Arg.imm 128, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun b1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b1.fst, Arg.imm 104, ()) } fun f1 =>
          Expr.load i64 (Arg.var f1.fst) fun vn1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a4Bv, Arg.imm 128, ()) } fun p2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var aPtr, Arg.var p2.fst, ()) } fun b2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var b2.fst, Arg.imm 112, ()) } fun f2 =>
          Expr.load i64 (Arg.var f2.fst) fun vd1 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_rat_lt_i64"
            (Arg.var tvnBv, Arg.var tvdBv, Arg.var vn1, Arg.var vd1, ()) fun r =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var r.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a4Bv, Arg.imm 128, ()) } fun q1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var q1.fst, ()) } fun c1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c1.fst, Arg.imm 104, ()) } fun g1 =>
             Expr.load i64 (Arg.var g1.fst) fun vn2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a4Bv, Arg.imm 128, ()) } fun q2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var q2.fst, ()) } fun c2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c2.fst, Arg.imm 112, ()) } fun g2 =>
             Expr.load i64 (Arg.var g2.fst) fun vd2 =>
             Expr.jump Jt.1 (Arg.var a4Bv, Arg.var vn2, Arg.var vd2, ()))
            (Expr.jump Jt.1 (Arg.var ctBv, Arg.var tvnBv, Arg.var tvdBv, ())))) m := by
  have hNv4 : (arcs[a4Bv.toNat]'ha4).uLoIdx < (arcs[a4Bv.toNat]'ha4).uHiIdx := by omega
  apply wp_join_group (ts := [i64, i64, i64]) (P := fun (ct', tvn', tvd', ()) ml =>
    ml = m ∧ ∃ hct' : ct'.toNat < arcs.length,
      ct'.toNat = vkSsiRayTopOfCycAux arcs heCyc slab cUp initA (a4Bv.toNat + 1) ∧
      (arcs[ct'.toNat]'hct').uLoIdx < (arcs[ct'.toNat]'hct').uHiIdx ∧
      tvn' = BitVec.ofInt 64 (arcs[ct'.toNat]'hct').vMidNum ∧
      tvd' = BitVec.ofNat 64 (arcs[ct'.toNat]'hct').vMidDen)
  · rintro _ ⟨ct', tvn', tvd', ⟨⟩⟩ m ⟨rfl, h⟩; apply vkSsi_wp_blk; exact hJ3b ct' tvn' tvd' h
  · intro Jt hJt
    apply vkSsi_ray_load_vnum aPtr ha4 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha4 hRoA hEq
    rw [htvnEq, htvdEq]
    apply vkSsi_wp_call_rat_lt_exact hRat hMidCt.1 hMidCt.2 hMid4.1 hMid4.2
    intro _ _ hRatTIff _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hT1
      have hbT := vkSsi_ray_ratLtB_of_eq1 hRatTIff
        (by have h := dcc_eq_t hT1; dsimp only [Arg.val] at h; exact h)
      apply vkSsi_ray_load_vnum aPtr ha4 hRoA hEq; apply vkSsi_ray_load_vden aPtr ha4 hRoA hEq
      apply vkSsi_wp_jump; refine hJt _ m ⟨rfl, ha4, ?_, hNv4, rfl, rfl⟩
      unfold vkSsiRayTopOfCycAux; dsimp only; rw [dcc_getD_eq arcs ha4]
      simp only [hCond4]; rw [← hctEq, dcc_getD_eq arcs hct]; simp [hbT]
    · intro hT0
      have hbF := vkSsi_ray_ratLtB_of_ne1 hRatTIff
        (by have h := dcc_eq_f hT0; dsimp only [Arg.val] at h; exact h)
      apply vkSsi_wp_jump; refine hJt _ m ⟨rfl, hct, ?_, hctNv, rfl, rfl⟩
      unfold vkSsiRayTopOfCycAux; dsimp only; rw [dcc_getD_eq arcs ha4]
      simp only [hCond4]; rw [← hctEq, dcc_getD_eq arcs hct]; simp [hbF]

private theorem vkSsi_ray_wp_l1_step {Γ : Env} {Q : Cont [i64]} {X : XPost} {m mR : Mem 64}
    (aPtr hcPtr : BitVec 64) {aBv sdBv cBv : BitVec 64} {hCap : Nat}
    {arcs : List VkSsiArcModel} {heCyc : List Nat} {F : Mem 64 → Prop} {Jsd : Cont [i64]}
    (ha1 : aBv.toNat < arcs.length) (haMax : aBv.toNat < vkSsiMaxArcs)
    (hhcB : 2 * aBv.toNat + 1 < heCyc.length) (hsdNa : sdBv.toNat = arcs.length)
    (hNone1 : vkSsiRayFindSeedAux arcs heCyc cBv.toNat aBv.toNat = none)
    (hRoA : VkSsiArcRoArrayAt aPtr arcs mR)
    (hm : (VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ Eq mR ⋆ F) m)
    (hJsd : ∀ sd' : BitVec 64,
      ((sd'.toNat = arcs.length ∧
        vkSsiRayFindSeedAux arcs heCyc cBv.toNat (aBv.toNat + 1) = none) ∨
       (sd'.toNat < arcs.length ∧
        vkSsiRayFindSeedAux arcs heCyc cBv.toNat (aBv.toNat + 1) = some sd'.toNat)) →
      wp Γ Q X (Expr.jump Jsd (Arg.var sd', ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var aBv, Arg.imm 128, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun b1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var b1.fst, Arg.imm 8, ()) } fun f1 =>
       Expr.load i64 (Arg.var f1.fst) fun ulo =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var aBv, Arg.imm 128, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var aPtr, Arg.var p2.fst, ()) } fun b2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var b2.fst, Arg.imm 16, ()) } fun f2 =>
       Expr.load i64 (Arg.var f2.fst) fun uhi =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                   args := (Arg.var ulo, Arg.var uhi, ()) } fun bnv =>
       Expr.jnz (Arg.var bnv.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var aBv, Arg.imm 2, ()) } fun e0 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var e0.fst, Arg.imm 8, ()) } fun o0 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hcPtr, Arg.var o0.fst, ()) } fun q0 =>
          Expr.load i64 (Arg.var q0.fst) fun v0 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var v0, Arg.var cBv, ()) } fun c0 =>
          Expr.jnz (Arg.var c0.fst) (Expr.jump Jsd (Arg.var aBv, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var aBv, Arg.imm 2, ()) } fun e1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var e1.fst, Arg.imm 1, ()) } fun e2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var e2.fst, Arg.imm 8, ()) } fun o1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hcPtr, Arg.var o1.fst, ()) } fun q1 =>
             Expr.load i64 (Arg.var q1.fst) fun v1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var v1, Arg.var cBv, ()) } fun c1 =>
             Expr.jnz (Arg.var c1.fst) (Expr.jump Jsd (Arg.var aBv, ()))
               (Expr.jump Jsd (Arg.var sdBv, ()))))
         (Expr.jump Jsd (Arg.var sdBv, ()))) m := by
  have hRo1 := hRoA.2 aBv.toNat ha1
  have hNoSeed : ¬ ((arcs[aBv.toNat]'ha1).uLoIdx < (arcs[aBv.toNat]'ha1).uHiIdx ∧
      (heCyc.getD (2 * aBv.toNat) 0 = cBv.toNat ∨
       heCyc.getD (2 * aBv.toNat + 1) 0 = cBv.toNat)) →
      wp Γ Q X (Expr.jump Jsd (Arg.var sdBv, ())) m := fun hNot =>
    hJsd sdBv (Or.inl ⟨hsdNa, by
      unfold vkSsiRayFindSeedAux; rw [hNone1]; dsimp only
      rw [dcc_getD_eq arcs ha1]; simp only [hNot, ↓reduceIte]⟩)
  apply vkSsi_wp_load_arc_fld (off := 8#64) ha1 hRoA (fperm% hm)
    hRo1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply vkSsi_wp_load_arc_fld (off := 16#64) ha1 hRoA (fperm% hm)
    hRo1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hNv1
    have hnv : (arcs[aBv.toNat]'ha1).uLoIdx < (arcs[aBv.toNat]'ha1).uHiIdx := by
      have h := dcc_ult_t hNv1; dsimp only [Arg.val] at h
      rwa [vkSsi_bv64_ofNat_toNat hRo1.2.1, vkSsi_bv64_ofNat_toNat hRo1.2.2.1] at h
    apply vkSsi_ray_wp_in_cyc hcPtr haMax hhcB (fperm% hm)
    · intro hInC
      refine hJsd aBv (Or.inr ⟨ha1, ?_⟩)
      unfold vkSsiRayFindSeedAux; rw [hNone1]; dsimp only; rw [dcc_getD_eq arcs ha1]
      have hC : (arcs[aBv.toNat]'ha1).uLoIdx < (arcs[aBv.toNat]'ha1).uHiIdx ∧
          (heCyc.getD (2 * aBv.toNat) 0 = cBv.toNat ∨
           heCyc.getD (2 * aBv.toNat + 1) 0 = cBv.toNat) := ⟨hnv, hInC⟩
      simp only [hC]; rfl
    · intro hNotC; exact hNoSeed (fun ⟨_, h⟩ => hNotC h)
  · intro hVert1
    have hNotNv : ¬ (arcs[aBv.toNat]'ha1).uLoIdx < (arcs[aBv.toNat]'ha1).uHiIdx := by
      have h := dcc_ult_f hVert1; dsimp only [Arg.val] at h
      rw [vkSsi_bv64_ofNat_toNat hRo1.2.1, vkSsi_bv64_ofNat_toNat hRo1.2.2.1] at h; omega
    exact hNoSeed (fun ⟨h, _⟩ => hNotNv h)

/-- 23a. [Tier 1] `brep_vkssi_dcel_ray_climb_cw` exact vertical-ray hole-enclosure climb WP. -/
public theorem brep_vkssi_dcel_ray_climb_cw_wp (Γ : Env)
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec) :
    ∀ xs m Q X, brepVkSsiDcelRayClimbCwSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_ray_climb_cw.body xs m Q X := by
  dsimp [brep_vkssi_dcel_ray_climb_cw]
  rintro ⟨aPtr, naBv, cBv, ncycBv, cycPtr, hcPtr, ⟨⟩⟩ m Q X
    ⟨arcs, cycles, heCyc, cycCap, hCap, R, hnaLo, hnaHi, rfl, rfl, hhcL, hArcMid, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆
      VkSsiU64CapArrayAt hcPtr heCyc hCap ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : (_ ⋆ Eq mR) m)
  have hRoA := hRoR mR hRm
  have hNaTo : (BitVec.ofNat 64 arcs.length).toNat = arcs.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  obtain ⟨_, _, _, _, ⟨hCycLe, hCycCap, _, _⟩, _⟩ :=
    sep_iff.mp (fperm% hmEq : (VkSsiDcelCycArrayAt cycPtr cycles cycCap ⋆ _) m)
  have hNcycTo : (BitVec.ofNat 64 cycles.length).toNat = cycles.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)
  have hHcEq : ∀ i, i < 2 * arcs.length → heCyc.getD i 0 = heCyc.getD i cycles.length := fun i hi =>
    by rw [dcc_nat_getD_eq heCyc (by omega), dcc_nat_getD_eq heCyc (by omega)]
  have hHcBound : ∀ i, i < 2 * arcs.length → heCyc.getD i 0 < 2 ^ 64 := fun i hi =>
    (vkSsiU64CapArray_load (by omega) (fperm% hmEq)).1
  have hArcMidOk : ∀ (i : Nat) (hi : i < arcs.length), (arcs[i]'hi).uLoIdx < (arcs[i]'hi).uHiIdx →
      vkSsiCoordOk (arcs[i]'hi).vMidNum ∧ (arcs[i]'hi).vMidDen ≤ vkSsiMaxCoordNat := fun i hi hnv =>
    ⟨(hArcMid i hi hnv).2.2, (hArcMid i hi hnv).2.1⟩
  unfold Func.wp brep_vkssi_dcel_ray_climb_cw_body
  floop_inv
    (inv := fun (sdBv, aBv, ()) ml => ml = m ∧ aBv.toNat ≤ arcs.length ∧
      ((sdBv.toNat = arcs.length ∧ vkSsiRayFindSeedAux arcs heCyc cBv.toNat aBv.toNat = none) ∨
       (sdBv.toNat < arcs.length ∧
        vkSsiRayFindSeedAux arcs heCyc cBv.toNat aBv.toNat = some sdBv.toNat)))
    (μ := fun (sdBv, aBv, ()) =>
      (arcs.length - aBv.toNat) + if sdBv.toNat = arcs.length then 1 else 0)
  · fjump; exact ⟨rfl, Nat.zero_le _, Or.inl ⟨hNaTo, rfl⟩⟩
  rename_i ih1 haLe hSdInv
  apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧
    ((sdBv.toNat = arcs.length ∧ vkSsiRayFindSeedAux arcs heCyc cBv.toNat arcs.length = none) ∨
     (sdBv.toNat < arcs.length ∧
      vkSsiRayFindSeedAux arcs heCyc cBv.toNat arcs.length = some sdBv.toNat)))
  · rintro _ ⟨⟩ m ⟨rfl, hSdAll⟩; apply vkSsi_wp_blk
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hSdEq
      have hsdNa : sdBv.toNat = arcs.length := by
        have h := congrArg BitVec.toNat (dcc_eq_t hSdEq); dsimp only [Arg.val] at h
        rwa [hNaTo] at h
      have hNone : vkSsiRayFindSeedAux arcs heCyc cBv.toNat arcs.length = none :=
        hSdAll.elim (fun h => h.2) (fun h => by omega)
      apply vkSsi_wp_ret1; dsimp only [Arg.val]; dsimp only at hQ
      unfold vkSsiRayClimbCwRef at hQ; rw [hNone] at hQ; exact hQ
    intro hSdNe
    have hsdLt : sdBv.toNat < arcs.length := hSdAll.elim (fun ⟨hEq, _⟩ => absurd
      (by dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; rw [hEq, hNaTo]) (dcc_eq_f hSdNe))
      (fun h => h.1)
    have hSdSome : vkSsiRayFindSeedAux arcs heCyc cBv.toNat arcs.length = some sdBv.toNat :=
      hSdAll.elim (fun h => by omega) (fun h => h.2)
    have hSdNv : (arcs[sdBv.toNat]'hsdLt).uLoIdx < (arcs[sdBv.toNat]'hsdLt).uHiIdx := by
      have := vkSsi_rayFindSeedAux_nonvert arcs heCyc cBv.toNat arcs.length sdBv.toNat hSdSome
      rwa [dcc_getD_eq arcs hsdLt] at this
    have hRoSd := hRoA.2 sdBv.toNat hsdLt
    have hSlabTo : (BitVec.ofNat 64 (arcs[sdBv.toNat]'hsdLt).uLoIdx).toNat =
        (arcs[sdBv.toNat]'hsdLt).uLoIdx := vkSsi_bv64_ofNat_toNat hRoSd.2.1
    apply vkSsi_wp_load_arc_fld (off := 8#64) hsdLt hRoA (fperm% hmEq)
      hRoSd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_ray_load_vnum aPtr hsdLt hRoA (fperm% hmEq)
    apply vkSsi_ray_load_vden aPtr hsdLt hRoA (fperm% hmEq)
    let slab := (arcs[sdBv.toNat]'hsdLt).uLoIdx
    floop_inv
      (inv := fun (a2Bv, caBv, cvnBv, cvdBv, maBv, mvnBv, mvdBv, ()) ml => ml = m ∧
        a2Bv.toNat ≤ arcs.length ∧
        let p := vkSsiRayExtremesAux arcs heCyc slab cBv.toNat a2Bv.toNat sdBv.toNat sdBv.toNat
        ∃ (hca : caBv.toNat < arcs.length) (hma : maBv.toNat < arcs.length),
          caBv.toNat = p.1 ∧ maBv.toNat = p.2 ∧
          (arcs[caBv.toNat]'hca).uLoIdx < (arcs[caBv.toNat]'hca).uHiIdx ∧
          (arcs[maBv.toNat]'hma).uLoIdx < (arcs[maBv.toNat]'hma).uHiIdx ∧
          cvnBv = BitVec.ofInt 64 (arcs[caBv.toNat]'hca).vMidNum ∧
          cvdBv = BitVec.ofNat 64 (arcs[caBv.toNat]'hca).vMidDen ∧
          mvnBv = BitVec.ofInt 64 (arcs[maBv.toNat]'hma).vMidNum ∧
          mvdBv = BitVec.ofNat 64 (arcs[maBv.toNat]'hma).vMidDen)
      (μ := fun (a2Bv, _, _, _, _, _, _, ()) => arcs.length - a2Bv.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, hsdLt, hsdLt, rfl, rfl, hSdNv, hSdNv, rfl, rfl, rfl, rfl⟩
    rename_i ih2 ha2Le hca2 hma2 hcaEq2 hmaEq2 hcaNv2 hmaNv2 hcvnEq hcvdEq hmvnEq hmvdEq
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro ha2Lt
      have ha2 : a2Bv.toNat < arcs.length := by
        have h := dcc_ult_t ha2Lt; dsimp only [Arg.val] at h; rwa [hNaTo] at h
      have hA21 := vkSsi_bv64_add1_toNat (x := a2Bv) (by unfold vkSsiMaxArcs at *; omega)
      have hRo2 := hRoA.2 a2Bv.toNat ha2
      apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
        (P := fun (ca', cvn', cvd', ma', mvn', mvd', ()) ml => ml = m ∧
          let p :=
            vkSsiRayExtremesAux arcs heCyc slab cBv.toNat (a2Bv.toNat + 1) sdBv.toNat sdBv.toNat
          ∃ (hca : ca'.toNat < arcs.length) (hma : ma'.toNat < arcs.length),
            ca'.toNat = p.1 ∧ ma'.toNat = p.2 ∧
            (arcs[ca'.toNat]'hca).uLoIdx < (arcs[ca'.toNat]'hca).uHiIdx ∧
            (arcs[ma'.toNat]'hma).uLoIdx < (arcs[ma'.toNat]'hma).uHiIdx ∧
            cvn' = BitVec.ofInt 64 (arcs[ca'.toNat]'hca).vMidNum ∧
            cvd' = BitVec.ofNat 64 (arcs[ca'.toNat]'hca).vMidDen ∧
            mvn' = BitVec.ofInt 64 (arcs[ma'.toNat]'hma).vMidNum ∧
            mvd' = BitVec.ofNat 64 (arcs[ma'.toNat]'hma).vMidDen)
      · rintro _ ⟨ca', cvn', cvd', ma', mvn', mvd', ⟨⟩⟩ m ⟨rfl, hNext⟩; apply vkSsi_wp_blk
        apply vkSsi_wp_add64; apply vkSsi_wp_jump
        exact ih2 (a2Bv + 1#64, ca', cvn', cvd', ma', mvn', mvd', ()) m (by dsimp only; omega)
          ⟨rfl, by dsimp only; omega, by dsimp only; rw [hA21]; exact hNext⟩
      · intro J2 hJ2
        have hKeep2 : ¬ ((arcs[a2Bv.toNat]'ha2).uLoIdx ≤ slab ∧
            slab < (arcs[a2Bv.toNat]'ha2).uHiIdx ∧
            (heCyc.getD (2 * a2Bv.toNat) 0 = cBv.toNat ∨
             heCyc.getD (2 * a2Bv.toNat + 1) 0 = cBv.toNat)) →
            wp Γ Q X (Expr.jump J2 (Arg.var caBv, Arg.var cvnBv, Arg.var cvdBv,
              Arg.var maBv, Arg.var mvnBv, Arg.var mvdBv, ())) m := fun hNot => by
          apply vkSsi_wp_jump
          refine hJ2 _ m ⟨rfl, hca2, hma2, ?_, ?_, hcaNv2, hmaNv2, hcvnEq, hcvdEq, hmvnEq,
            hmvdEq⟩ <;> { unfold vkSsiRayExtremesAux; dsimp only; rw [dcc_getD_eq arcs ha2]
                          simp only [hNot, ↓reduceIte]; first | exact hcaEq2 | exact hmaEq2 }
        apply vkSsi_ray_wp_slab_guard aPtr ha2 hRoA (fperm% hmEq)
        · intro hlo hhi; rw [hSlabTo] at hlo hhi
          have hNv2 : (arcs[a2Bv.toNat]'ha2).uLoIdx < (arcs[a2Bv.toNat]'ha2).uHiIdx := by omega
          apply wp_join_group (ts := []) (P := fun () ml =>
            ml = m ∧ (heCyc.getD (2 * a2Bv.toNat) 0 = cBv.toNat ∨
              heCyc.getD (2 * a2Bv.toNat + 1) 0 = cBv.toNat))
          · rintro _ ⟨⟩ m ⟨rfl, hInC⟩; apply vkSsi_wp_blk
            apply vkSsi_ray_wp_l2_update hRat aPtr ha2 hca2 hma2 hcaEq2 hmaEq2 ⟨hlo, hhi, hInC⟩
              (hArcMidOk _ ha2 hNv2) (hArcMidOk _ hca2 hcaNv2) (hArcMidOk _ hma2 hmaNv2)
              hcaNv2 hmaNv2 hcvnEq hcvdEq hmvnEq hmvdEq hRoA (fperm% hmEq)
            intro ca' cvn' cvd' ma' mvn' mvd' _ h; apply vkSsi_wp_jump
            exact hJ2 (ca', cvn', cvd', ma', mvn', mvd', ()) m ⟨rfl, h⟩
          · intro Jc hJc
            apply vkSsi_ray_wp_in_cyc hcPtr
              (by dsimp only [Arg.val]; unfold vkSsiMaxArcs at *; omega)
              (by dsimp only [Arg.val]; omega) (fperm% hmEq)
            · intro hInC; apply vkSsi_wp_jump; exact hJc () m ⟨rfl, hInC⟩
            · intro hNotC; exact hKeep2 (fun ⟨_, _, h⟩ => hNotC h)
        · intro hNotSl; rw [hSlabTo] at hNotSl; exact hKeep2 (fun ⟨h1, h2, _⟩ => hNotSl ⟨h1, h2⟩)
    -- Exit Loop 2 -> Loop 3: climb up to n_arcs steps
    intro ha2Ge
    have ha2Eq : a2Bv.toNat = arcs.length := by
      have h := dcc_ult_f ha2Ge; dsimp only [Arg.val] at h; rw [hNaTo] at h; omega
    have hExtEq : (caBv.toNat, maBv.toNat) =
        vkSsiRayExtremesAux arcs heCyc slab cBv.toNat arcs.length sdBv.toNat sdBv.toNat := by
      rw [← ha2Eq]; exact Prod.ext hcaEq2 hmaEq2
    have hRefStart : vkSsiRayClimbCwRef arcs cBv.toNat cycles heCyc =
        vkSsiRayClimbStep arcs cycles heCyc slab maBv.toNat arcs.length caBv.toNat := by
      unfold vkSsiRayClimbCwRef; rw [hSdSome]; dsimp only
      have hSlEq : (arcs.getD sdBv.toNat default).uLoIdx = slab := by
        rw [dcc_getD_eq arcs hsdLt]
      rw [hSlEq, ← hExtEq]
    floop_inv
      (inv := fun (_, ca3Bv, cvn3Bv, cvd3Bv, stpBv, ()) ml =>
        ml = m ∧ stpBv.toNat ≤ arcs.length ∧
        ∃ hca3 : ca3Bv.toNat < arcs.length,
          (arcs[ca3Bv.toNat]'hca3).uLoIdx < (arcs[ca3Bv.toNat]'hca3).uHiIdx ∧
          cvn3Bv = BitVec.ofInt 64 (arcs[ca3Bv.toNat]'hca3).vMidNum ∧
          cvd3Bv = BitVec.ofNat 64 (arcs[ca3Bv.toNat]'hca3).vMidDen ∧
          vkSsiRayClimbStep arcs cycles heCyc slab maBv.toNat (arcs.length - stpBv.toNat)
            ca3Bv.toNat = vkSsiRayClimbCwRef arcs cBv.toNat cycles heCyc)
      (μ := fun (_, _, _, _, stpBv, ()) => arcs.length - stpBv.toNat)
    · fjump
      exact ⟨rfl, Nat.zero_le _, hca2, hcaNv2, hcvnEq, hcvdEq, by simpa using hRefStart.symm⟩
    rename_i ih3 hstpLe hca3 hca3Nv hcvn3Eq hcvd3Eq hStepEq
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hstpLt
      have hstp : stpBv.toNat < arcs.length := by
        have h := dcc_ult_t hstpLt; dsimp only [Arg.val] at h; rwa [hNaTo] at h
      have hStp1 := vkSsi_bv64_add1_toNat (x := stpBv) (by unfold vkSsiMaxArcs at *; omega)
      have hStepUnf : arcs.length - stpBv.toNat = (arcs.length - (stpBv.toNat + 1)) + 1 := by omega
      rw [hStepUnf, vkSsiRayClimbStep] at hStepEq
      -- Loop 3a: find unique lowest arc strictly above ca3Bv on slab
      floop_inv
        (inv := fun (a3Bv, baBv, ()) ml => ml = m ∧ a3Bv.toNat ≤ arcs.length ∧
          ((baBv.toNat = arcs.length ∧
            vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat a3Bv.toNat = some none) ∨
           (baBv.toNat < arcs.length ∧
            vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat a3Bv.toNat =
              some (some baBv.toNat))))
        (μ := fun (a3Bv, _, ()) => arcs.length - a3Bv.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, Or.inl ⟨hNaTo, rfl⟩⟩
      rename_i ih3a ha3Le hBaInv
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro ha3Lt
        have ha3 : a3Bv.toNat < arcs.length := by
          have h := dcc_ult_t ha3Lt; dsimp only [Arg.val] at h; rwa [hNaTo] at h
        have hA31 := vkSsi_bv64_add1_toNat (x := a3Bv) (by unfold vkSsiMaxArcs at *; omega)
        have hRetErr :
            vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat (a3Bv.toNat + 1) = none →
            Q (0xFFFFFFFFFFFFFFFF#64, ()) m := fun hN => by
          have hAllN := vkSsi_rayNextAboveAux_none_mono arcs slab ca3Bv.toNat maBv.toNat hN
            arcs.length (by omega)
          rw [hAllN] at hStepEq; dsimp only at hStepEq hQ; rw [← hStepEq] at hQ; exact hQ
        apply wp_join_group (ts := [i64]) (P := fun (ba', ()) ml => ml = m ∧
          ((ba'.toNat = arcs.length ∧
            vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat (a3Bv.toNat + 1) = some none) ∨
           (ba'.toNat < arcs.length ∧
            vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat (a3Bv.toNat + 1) =
              some (some ba'.toNat))))
        · rintro _ ⟨ba', ⟨⟩⟩ m ⟨rfl, hNext⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ih3a (a3Bv + 1#64, ba', ()) m (by dsimp only; omega)
            ⟨rfl, by dsimp only; omega, by dsimp only; rw [hA31]; exact hNext⟩
        · intro J3a hJ3a
          have hSkip3a : ¬ ((arcs[a3Bv.toNat]'ha3).uLoIdx ≤ slab ∧
              slab < (arcs[a3Bv.toNat]'ha3).uHiIdx) →
              wp Γ Q X (Expr.jump J3a (Arg.var baBv, ())) m := fun hNot => by
            apply vkSsi_wp_jump; refine hJ3a (baBv, ()) m ⟨rfl, ?_⟩
            unfold vkSsiRayNextAboveAux; dsimp only
            rcases hBaInv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rw [h2]; dsimp only; rw [dcc_getD_eq arcs ha3]; simp [hNot, h1]
            · right; rw [h2]; dsimp only; rw [dcc_getD_eq arcs ha3]; simp [hNot, h1]
          apply vkSsi_ray_wp_slab_guard aPtr ha3 hRoA (fperm% hmEq)
          · intro hlo hhi; rw [hSlabTo] at hlo hhi
            have hNv3 : (arcs[a3Bv.toNat]'ha3).uLoIdx < (arcs[a3Bv.toNat]'ha3).uHiIdx := by omega
            have hMid3 := hArcMidOk a3Bv.toNat ha3 hNv3
            apply vkSsi_ray_load_vnum aPtr ha3 hRoA (fperm% hmEq)
            apply vkSsi_ray_load_vden aPtr ha3 hRoA (fperm% hmEq)
            rw [hcvn3Eq, hcvd3Eq]
            apply vkSsi_wp_call_rat_lt_exact hRat (hArcMidOk _ hca3 hca3Nv).1
              (hArcMidOk _ hca3 hca3Nv).2 hMid3.1 hMid3.2
            intro gtCur _ hGtIff _
            let bestOpt : Option Nat := if baBv.toNat = arcs.length then none else some baBv.toNat
            let nextBestOpt := vkSsiRayNextBest arcs ca3Bv.toNat a3Bv.toNat bestOpt
            have hBaEq : vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat a3Bv.toNat =
                some bestOpt := by
              rcases hBaInv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · dsimp only [bestOpt]; simp only [h1, ↓reduceIte]; exact h2
              · dsimp only [bestOpt]; simp only [show baBv.toNat ≠ arcs.length by omega, ↓reduceIte]
                exact h2
            have hUnfEq : vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat (a3Bv.toNat + 1) =
                match nextBestOpt with
                | none => none
                | some bo =>
                  let a := arcs[a3Bv.toNat]'ha3; let am := arcs[maBv.toNat]'hma2
                  if a3Bv.toNat ≠ maBv.toNat ∧
                     !vkSsiRatLtB a.vMidNum a.vMidDen am.vMidNum am.vMidDen ∧
                     !vkSsiRatLtB am.vMidNum am.vMidDen a.vMidNum a.vMidDen then none
                  else some bo := by
              unfold vkSsiRayNextAboveAux; rw [hBaEq]; dsimp only [slab]
              simp only [dcc_getD_eq arcs ha3, dcc_getD_eq arcs hma2, hlo, hhi, and_self,
                ↓reduceIte, nextBestOpt, vkSsiRayNextBest]; rfl
            apply wp_join_group (ts := [i64]) (P := fun (ba1, ()) ml => ml = m ∧
              ((ba1.toNat = arcs.length ∧ nextBestOpt = some none) ∨
               (ba1.toNat < arcs.length ∧ nextBestOpt = some (some ba1.toNat))))
            · rintro _ ⟨ba1, ⟨⟩⟩ m ⟨rfl, hNb⟩; apply vkSsi_wp_blk
              apply vkSsi_ray_wp_min_tie hRat aPtr ha3 hma2 hMid3 (hArcMidOk _ hma2 hmaNv2)
                hmvnEq hmvdEq hRoA (fperm% hmEq)
              · intro hneM hNot1 hNot2; apply hRetErr; rw [hUnfEq]
                rcases hNb with ⟨_, h⟩ | ⟨_, h⟩ <;> { rw [h]; simp [hneM, hNot1, hNot2] }
              · intro hNoT; apply vkSsi_wp_jump; refine hJ3a (ba1, ()) m ⟨rfl, ?_⟩
                rw [hUnfEq]
                rcases hNb with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; rw [h2]; dsimp only; simp only [hNoT, ↓reduceIte]; exact ⟨h1, trivial⟩
                · right; rw [h2]; dsimp only; simp only [hNoT, ↓reduceIte]; exact ⟨h1, trivial⟩
            · intro Jnb hJnb
              apply vkSsi_ray_wp_l3a_step hRat aPtr hNaTo ha3 hca3 hMid3
                (hArcMidOk _ hca3 hca3Nv) hArcMidOk hGtIff hBaInv hRoA (fperm% hmEq)
                (fun hN => hRetErr (by rw [hUnfEq]; dsimp only [nextBestOpt, bestOpt]; rw [hN]))
              intro ba1 _ hNb; apply vkSsi_wp_jump; exact hJnb (ba1, ()) m ⟨rfl, hNb⟩
          · intro hNotSl; rw [hSlabTo] at hNotSl; exact hSkip3a hNotSl
      intro ha3Ge
      have ha3Eq : a3Bv.toNat = arcs.length := by
        have h := dcc_ult_f ha3Ge; dsimp only [Arg.val] at h; rw [hNaTo] at h; omega
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hBaNa
        have hbaEq : baBv.toNat = arcs.length := by
          have h := congrArg BitVec.toNat (dcc_eq_t hBaNa); dsimp only [Arg.val] at h
          rwa [hNaTo] at h
        have hSomeNone : vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat arcs.length =
            some none := by
          rw [← ha3Eq]; exact hBaInv.elim (fun h => h.2) (fun h => by omega)
        rw [hSomeNone] at hStepEq; dsimp only at hStepEq hQ
        apply vkSsi_wp_ret1; rw [← hStepEq] at hQ; exact hQ
      intro hBaNe
      have hbaLt : baBv.toNat < arcs.length :=
        hBaInv.elim (fun ⟨hEq, _⟩ => absurd (by
          dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; rw [hEq, hNaTo]) (dcc_eq_f hBaNe))
          (fun h => h.1)
      have hSomeBa : vkSsiRayNextAboveAux arcs slab ca3Bv.toNat maBv.toNat arcs.length =
          some (some baBv.toNat) := by
        rw [← ha3Eq]; exact hBaInv.elim (fun h => by omega) (fun h => h.2)
      rw [hSomeBa] at hStepEq; dsimp only at hStepEq
      obtain ⟨_, hHbBa⟩ :=
        vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : baBv.toNat < vkSsiMaxArcs)
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply vkSsi_wp_load_u64cap_idx hcPtr (by dsimp only [Arg.val]; rw [hHbBa]; omega)
        (fperm% hmEq)
      let cUp := heCyc.getD (2 * baBv.toNat + 1) cycles.length
      have hcUpEq : heCyc.getD (baBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat 0 = cUp := by
        rw [hHbBa]; exact hHcEq _ (by omega)
      have hcUpTo : (BitVec.ofNat 64 cUp).toNat = cUp := vkSsi_bv64_ofNat_toNat
        (by dsimp only [cUp]; rw [← hHcEq _ (by omega)]; exact hHcBound _ (by omega))
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hcUpGe
        have hGe : ¬ cUp < cycles.length := by
          have h := (by
            simp only [CmpOp.evalBits, Arg.val] at hcUpGe
            have := BitVec.ule_iff_le.mp hcUpGe; rwa [BitVec.le_def] at this :
            (BitVec.ofNat 64 cycles.length).toNat ≤ (BitVec.ofNat 64 _).toNat)
          rw [hcUpEq, hcUpTo, hNcycTo] at h; omega
        dsimp only [cUp] at hGe; simp only [hGe, ↓reduceDIte] at hStepEq
        apply vkSsi_wp_ret1; dsimp only at hQ; rw [← hStepEq] at hQ; exact hQ
      intro hcUpOk
      have hcUpLt : cUp < cycles.length := by
        have h := dcc_uge_f hcUpOk; dsimp only [Arg.val] at h
        rwa [hcUpEq, hcUpTo, hNcycTo] at h
      have hcUpLt' : heCyc.getD (2 * baBv.toNat + 1) cycles.length < cycles.length := hcUpLt
      simp only [hcUpLt', ↓reduceDIte] at hStepEq
      have hInUp := (vkSsiDcelCycArray_load_fld (fld := 0) hcUpLt (by decide) (fperm% hmEq)).1
      apply vkSsi_wp_load_cyc_fld cycPtr (fld := 3) rfl (by decide)
        (by dsimp only [Arg.val]; rw [hcUpEq, hcUpTo]; exact hcUpLt) (fperm% hmEq)
      apply vkSsi_wp_cmp32; apply vkSsi_wp_jnz
      · intro hOri1
        have hOriEq : (cycles[cUp]'hcUpLt).orient = 1 := by
          simp only [CmpOp.evalBits, Arg.val, vkSsiDcelCycU32s, List.getElem_cons_succ,
            List.getElem_cons_zero] at hOri1
          have h := congrArg BitVec.toNat (of_decide_eq_true hOri1)
          simp only [hcUpEq, hcUpTo, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hInUp.2.2.2.1] at h; exact h
        dsimp only [cUp] at hOriEq; simp only [hOriEq, ↓reduceIte] at hStepEq
        apply vkSsi_wp_load_cyc_0 cycPtr
          (by dsimp only [Arg.val]; rw [hcUpEq, hcUpTo]; exact hcUpLt) (fperm% hmEq)
        apply vkSsi_wp_zext32; apply vkSsi_wp_ret1
        dsimp only [Arg.val]; dsimp only at hQ
        simp only [hcUpEq, hcUpTo, vkSsi_dcel_zext_ofNat32 hInUp.1]; rw [← hStepEq] at hQ; exact hQ
      intro hOriNe1
      have hOriNe : (cycles[cUp]'hcUpLt).orient ≠ 1 := fun h1 => by
        simp only [CmpOp.evalBits, Arg.val, vkSsiDcelCycU32s, List.getElem_cons_succ,
          List.getElem_cons_zero] at hOriNe1
        exact of_decide_eq_false hOriNe1 (by simp only [hcUpEq, hcUpTo, h1]; rfl)
      dsimp only [cUp] at hOriNe; simp only [hOriNe, ↓reduceIte] at hStepEq
      have hBaNv : (arcs[baBv.toNat]'hbaLt).uLoIdx < (arcs[baBv.toNat]'hbaLt).uHiIdx := by
        have := vkSsi_rayNextAboveAux_nonvert arcs slab ca3Bv.toNat maBv.toNat
          arcs.length baBv.toNat hSomeBa
        rwa [dcc_getD_eq arcs hbaLt] at this
      apply vkSsi_ray_load_vnum aPtr hbaLt hRoA (fperm% hmEq)
      apply vkSsi_ray_load_vden aPtr hbaLt hRoA (fperm% hmEq)
      floop_inv
        (inv := fun (a4Bv, ctBv, tvnBv, tvdBv, ()) ml => ml = m ∧ a4Bv.toNat ≤ arcs.length ∧
          ∃ hct : ctBv.toNat < arcs.length,
            ctBv.toNat = vkSsiRayTopOfCycAux arcs heCyc slab cUp baBv.toNat a4Bv.toNat ∧
            (arcs[ctBv.toNat]'hct).uLoIdx < (arcs[ctBv.toNat]'hct).uHiIdx ∧
            tvnBv = BitVec.ofInt 64 (arcs[ctBv.toNat]'hct).vMidNum ∧
            tvdBv = BitVec.ofNat 64 (arcs[ctBv.toNat]'hct).vMidDen)
        (μ := fun (a4Bv, _, _, _, ()) => arcs.length - a4Bv.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, hbaLt, rfl, hBaNv, rfl, rfl⟩
      rename_i ih3b ha4Le hct hctEq hctNv htvnEq htvdEq
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro ha4Lt
        have ha4 : a4Bv.toNat < arcs.length := by
          have h := dcc_ult_t ha4Lt; dsimp only [Arg.val] at h; rwa [hNaTo] at h
        have hA41 := vkSsi_bv64_add1_toNat (x := a4Bv) (by unfold vkSsiMaxArcs at *; omega)
        apply wp_join_group (ts := [i64, i64, i64]) (P := fun (ct', tvn', tvd', ()) ml => ml = m ∧
          ∃ hct' : ct'.toNat < arcs.length,
            ct'.toNat = vkSsiRayTopOfCycAux arcs heCyc slab cUp baBv.toNat (a4Bv.toNat + 1) ∧
            (arcs[ct'.toNat]'hct').uLoIdx < (arcs[ct'.toNat]'hct').uHiIdx ∧
            tvn' = BitVec.ofInt 64 (arcs[ct'.toNat]'hct').vMidNum ∧
            tvd' = BitVec.ofNat 64 (arcs[ct'.toNat]'hct').vMidDen)
        · rintro _ ⟨ct', tvn', tvd', ⟨⟩⟩ m ⟨rfl, hNext⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ih3b (a4Bv + 1#64, ct', tvn', tvd', ()) m (by dsimp only; omega)
            ⟨rfl, by dsimp only; omega, by dsimp only; rw [hA41]; exact hNext⟩
        · intro J3b hJ3b
          have hKeep3b : ¬ ((arcs[a4Bv.toNat]'ha4).uLoIdx ≤ slab ∧
              slab < (arcs[a4Bv.toNat]'ha4).uHiIdx ∧
              (heCyc.getD (2 * a4Bv.toNat) 0 = cUp ∨ heCyc.getD (2 * a4Bv.toNat + 1) 0 = cUp)) →
              wp Γ Q X (Expr.jump J3b (Arg.var ctBv, Arg.var tvnBv, Arg.var tvdBv, ())) m :=
            fun hNot => by
              apply vkSsi_wp_jump; refine hJ3b _ m ⟨rfl, hct, ?_, hctNv, htvnEq, htvdEq⟩
              unfold vkSsiRayTopOfCycAux; dsimp only; rw [dcc_getD_eq arcs ha4]
              simp only [hNot, ↓reduceIte]; exact hctEq
          apply vkSsi_ray_wp_slab_guard aPtr ha4 hRoA (fperm% hmEq)
          · intro hlo hhi; rw [hSlabTo] at hlo hhi
            have hNv4 : (arcs[a4Bv.toNat]'ha4).uLoIdx < (arcs[a4Bv.toNat]'ha4).uHiIdx := by omega
            apply wp_join_group (ts := []) (P := fun () ml =>
              ml = m ∧ (heCyc.getD (2 * a4Bv.toNat) 0 = cUp ∨
                heCyc.getD (2 * a4Bv.toNat + 1) 0 = cUp))
            · rintro _ ⟨⟩ m ⟨rfl, hInUp⟩; apply vkSsi_wp_blk
              apply vkSsi_ray_wp_l3b_update hRat aPtr ha4 hct hctEq ⟨hlo, hhi, hInUp⟩
                (hArcMidOk _ ha4 hNv4) (hArcMidOk _ hct hctNv) hctNv htvnEq htvdEq hRoA
                (fperm% hmEq)
              intro ct' tvn' tvd' h; apply vkSsi_wp_jump
              exact hJ3b (ct', tvn', tvd', ()) m ⟨rfl, h⟩
            · intro Jc4 hJc4
              apply vkSsi_ray_wp_in_cyc hcPtr
                (by dsimp only [Arg.val]; unfold vkSsiMaxArcs at *; omega)
                (by dsimp only [Arg.val]; omega) (fperm% hmEq)
              · intro hInUp; dsimp only [Arg.val] at hInUp; rw [hcUpEq, hcUpTo] at hInUp
                apply vkSsi_wp_jump; exact hJc4 () m ⟨rfl, hInUp⟩
              · intro hNotUp; dsimp only [Arg.val] at hNotUp; rw [hcUpEq, hcUpTo] at hNotUp
                exact hKeep3b (fun ⟨_, _, h⟩ => hNotUp h)
          · intro hNotSl; rw [hSlabTo] at hNotSl; exact hKeep3b (fun ⟨h1, h2, _⟩ => hNotSl ⟨h1, h2⟩)
      intro ha4Ge
      have ha4Eq : a4Bv.toNat = arcs.length := by
        have h := dcc_ult_f ha4Ge; dsimp only [Arg.val] at h; rw [hNaTo] at h; omega
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ih3 (a4Bv, ctBv, tvnBv, tvdBv, stpBv + 1#64, ()) m (by dsimp only; omega)
        ⟨rfl, by dsimp only; omega, hct, hctNv, htvnEq, htvdEq, by
          dsimp only; rw [hStp1, hctEq, ha4Eq]; exact hStepEq⟩
    -- Exit Loop 3: exhausted n_arcs steps -> return 0xFFFFFFFFFFFFFFFF
    intro hstpGe
    have hstpEq : stpBv.toNat = arcs.length := by
      have h := dcc_ult_f hstpGe; dsimp only [Arg.val] at h; rw [hNaTo] at h; omega
    rw [hstpEq, Nat.sub_self, vkSsiRayClimbStep] at hStepEq
    apply vkSsi_wp_ret1; dsimp only at hQ; rw [← hStepEq] at hQ; exact hQ
  · intro J1 hJ1
    -- Loop 1 body: while (a < n_arcs && seed_a == n_arcs)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro ha1Lt
      have ha1 : aBv.toNat < arcs.length := by
        have h := dcc_ult_t ha1Lt; dsimp only [Arg.val] at h; rwa [hNaTo] at h
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hSdEq
        have hsdNa : sdBv.toNat = arcs.length := by
          have h := congrArg BitVec.toNat (dcc_eq_t hSdEq); dsimp only [Arg.val] at h
          rwa [hNaTo] at h
        have hNone1 : vkSsiRayFindSeedAux arcs heCyc cBv.toNat aBv.toNat = none :=
          hSdInv.elim (fun h => h.2) (fun h => by omega)
        have hA1 := vkSsi_bv64_add1_toNat (x := aBv) (by unfold vkSsiMaxArcs at *; omega)
        have hRo1 := hRoA.2 aBv.toNat ha1
        apply wp_join_group (ts := [i64]) (P := fun (sd', ()) ml =>
          ml = m ∧
          ((sd'.toNat = arcs.length ∧
            vkSsiRayFindSeedAux arcs heCyc cBv.toNat (aBv.toNat + 1) = none) ∨
           (sd'.toNat < arcs.length ∧
            vkSsiRayFindSeedAux arcs heCyc cBv.toNat (aBv.toNat + 1) = some sd'.toNat)))
        · rintro _ ⟨sd', ⟨⟩⟩ m ⟨rfl, hNext⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ih1 (sd', aBv + 1#64, ()) m
            (by dsimp only; rw [hA1, hsdNa]; simp only [↓reduceIte]; split <;> omega)
            ⟨rfl, by dsimp only; omega, by dsimp only; rw [hA1]; exact hNext⟩
        · intro Jsd hJsd
          apply vkSsi_ray_wp_l1_step aPtr hcPtr ha1 (by unfold vkSsiMaxArcs at *; omega)
            (by omega) hsdNa hNone1 hRoA (fperm% hmEq)
          intro sd' hN; apply vkSsi_wp_jump; exact hJsd (sd', ()) m ⟨rfl, hN⟩
      · intro hSdNe
        have hSome1 : sdBv.toNat < arcs.length ∧
            vkSsiRayFindSeedAux arcs heCyc cBv.toNat aBv.toNat = some sdBv.toNat :=
          hSdInv.elim (fun ⟨hEq, _⟩ => absurd (by
            dsimp only [Arg.val]; apply BitVec.eq_of_toNat_eq; rw [hEq, hNaTo]) (dcc_eq_f hSdNe)) id
        apply vkSsi_wp_jump
        exact hJ1 () m ⟨rfl, Or.inr ⟨hSome1.1,
          vkSsi_rayFindSeedAux_some_mono arcs heCyc cBv.toNat hSome1.2 arcs.length haLe⟩⟩
    · intro ha1Ge
      have ha1Eq : aBv.toNat = arcs.length := by
        have h := dcc_ult_f ha1Ge; dsimp only [Arg.val] at h; rw [hNaTo] at h; omega
      apply vkSsi_wp_jump; rw [ha1Eq] at hSdInv; exact hJ1 () m ⟨rfl, hSdInv⟩

#assert_std3 brep_vkssi_dcel_ray_climb_cw_wp

end LeanQbe.T.Examples.BRep.Proofs
