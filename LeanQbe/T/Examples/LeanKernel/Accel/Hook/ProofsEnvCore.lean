/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Read-Only Structural Equality `WP` Proofs (`Accel/Hook/ProofsEnvCore`)

Proves `6` `lkHookEnvCore` functions against their `SpecEnv` contracts
(`0` `sorry`/`admit`/`native_decide`, `<= std3`, preserving `Eq m_ro` identically):
- `lk_ro_name_last_part_eq_wp`
- `lk_ro_name_eq_wp`
- `lk_ro_list_name_eq_wp`
- `lk_ro_level_eq_buf_wp`
- `lk_ro_list_level_eq_buf_wp`
- `lk_ro_lit_eq_wp`
(See `Hook/ProofsEnvExpr.lean` for `lk_ro_expr_eq_wp`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase

/-! ## 1. Shared Pure & `array64` Pair-Stack Helpers -/

public section

theorem bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : BitVec 64)).toNat = 2 * x.toNat := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt hx]

theorem bv64_pair_addr0 {base sp : BitVec 64} (h : 16 * sp.toNat < 2 ^ 64) :
    base + (sp <<< (1 : BitVec 64)) * 8#64 = base + BitVec.ofNat 64 (8 * (2 * sp.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv64_shl1_toNat (by omega), show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_pair_addr1 {base sp : BitVec 64} (h : 16 * sp.toNat + 8 < 2 ^ 64) :
    base + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64 =
      base + BitVec.ofNat 64 (8 * (2 * sp.toNat + 1)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, bv64_shl1_toNat (by omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_pair_idx0 {sp : BitVec 64} (h : 16 * sp.toNat < 2 ^ 64) :
    (sp <<< 1).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * sp.toNat := by
  have h1 : (sp <<< 1).toNat = 2 * sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  rw [h1]; omega

theorem bv64_pair_idx1 {sp : BitVec 64} (h : 16 * sp.toNat + 8 < 2 ^ 64) :
    ((sp <<< 1).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * sp.toNat + 1 := by
  have h1 : (sp <<< 1).toNat = 2 * sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  rw [h1]; omega

theorem bv64_pair_idx0' {sp : BitVec 64} (h : 16 * sp.toNat < 2 ^ 64) :
    (sp <<< 1 * 8#64).toNat / 8 = 2 * sp.toNat := by
  have h1 : (sp <<< 1).toNat = 2 * sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h1, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_pair_idx1' {sp : BitVec 64} (h : 16 * sp.toNat + 8 < 2 ^ 64) :
    ((sp <<< 1 + 1#64) * 8#64).toNat / 8 = 2 * sp.toNat + 1 := by
  have h1 : (sp <<< 1).toNat = 2 * sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, BitVec.toNat_add, h1,
    show (1#64 : BitVec 64).toNat = 1 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem array64_split_at {p : BitVec 64} {ws : List (BitVec 64)} {k : Nat}
    (hk : k ≤ ws.length) :
    array64 p ws =
      (array64 p (ws.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  calc array64 p ws
      = array64 p (ws.take k ++ ws.drop k) := by rw [List.take_append_drop]
    _ = (array64 p (ws.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
        rw [array64_append, List.length_take_of_le hk]

theorem ws_set_pair_get {ws : List (BitVec 64)} {sp : Nat} {x y : BitVec 64}
    (h1 : 2 * sp + 1 < ws.length) :
    let ws' := (ws.set (2 * sp) x).set (2 * sp + 1) y
    ws'.length = ws.length ∧
    ws'[2 * sp]'(by simp [ws']; omega) = x ∧
    ws'[2 * sp + 1]'(by simp [ws']; omega) = y ∧
    ∀ (k : Nat) (hk : k < sp),
      ws'[2 * k]'(by simp [ws']; omega) = ws[2 * k]'(by omega) ∧
      ws'[2 * k + 1]'(by simp [ws']; omega) = ws[2 * k + 1]'(by omega) := by
  intro ws'
  refine ⟨by simp [ws'], ?_, ?_, ?_⟩
  · simp [ws', List.getElem_set_ne (by omega : 2 * sp + 1 ≠ 2 * sp)]
  · simp [ws']
  · intro k hk
    exact ⟨by simp [ws', List.getElem_set_ne (by omega : 2 * sp + 1 ≠ 2 * k),
        List.getElem_set_ne (by omega : 2 * sp ≠ 2 * k)],
      by simp [ws', List.getElem_set_ne (by omega : 2 * sp + 1 ≠ 2 * k + 1),
        List.getElem_set_ne (by omega : 2 * sp ≠ 2 * k + 1)]⟩

end

private theorem roName_lastPartEq_refl (n : RoNameVal) : n.lastPartEq n = true := by
  cases n <;> simp [RoNameVal.lastPartEq]

private theorem roName_depth_zero_anon {n : RoNameVal} (h : n.depth = 0) : n = .anon := by
  cases n <;> simp [RoNameVal.depth] at h ⊢

private theorem roName_isPtr_of_ne_anon {m_ro : Mem 64} {a : BitVec 64} {n : RoNameVal}
    (ha : RoName m_ro a n) (hne : a ≠ 1#64) :
    a ≠ 0#64 ∧ (a &&& 1#64) = 0#64 := by
  cases n with
  | anon => exact absurd ha hne
  | str _ _ _ => rcases ha with ⟨_, _, _, h0, hev, _⟩; exact ⟨h0, hev⟩
  | num _ _ _ => rcases ha with ⟨_, _, _, h0, hev, _⟩; exact ⟨h0, hev⟩

/-! ## 2. `lk_ro_name_last_part_eq`, `lk_ro_name_eq`, `lk_ro_list_name_eq` -/

public section

theorem lk_ro_name_last_part_eq_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    (hStrEq : Γ.Has "lk_ro_string_eq" lkRoStringEqSpec) :
    ∀ xs m Q X, lkRoNameLastPartEqSpec xs m Q X →
      Func.wp Γ lk_ro_name_last_part_eq.body xs m Q X := by
  dsimp [lk_ro_name_last_part_eq]
  rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨m_ro, na, nb, R, ha, hb, hm, hQ⟩
  unfold Func.wp lk_ro_name_last_part_eq_body
  by_cases hab : a = b
  · subst hab; rw [roName_det ha hb, roName_lastPartEq_refl] at hQ
    sym => fsteps
  · cases na with
    | anon =>
      have ha1 : a = 1#64 := ha; subst ha1
      cases nb with
      | anon => exact absurd hb.symm hab
      | str _ _ _ | num _ _ _ => simp [RoNameVal.lastPartEq] at hQ; sym => fsteps
    | str pa sa haH =>
      rcases ha with ⟨hdra, pprea, pstra, hnea, heva, htaga, hcaH, _, hcstra, _, _, hstra⟩
      have hneA1 : a ≠ 1#64 := by intro h; rw [h] at heva; cases heva
      cases nb with
      | anon =>
        have hb1 : b = 1#64 := hb; subst hb1; simp [RoNameVal.lastPartEq] at hQ; sym => fsteps
      | str pb sb hbH =>
        rcases hb with ⟨hdrb, ppreb, pstrb, hneb, hevb, htagb, hcbH, _, hcstrb, _, _, hstrb⟩
        have hneB1 : b ≠ 1#64 := by intro h; rw [h] at hevb; cases hevb
        simp only [RoNameVal.lastPartEq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcstra) hm ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcstrb) hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_string_eq hStrEq hstra hstrb hm ?_
          fsteps
      | num pb nbN hbH =>
        rcases hb with ⟨hdrb, ppreb, pnatb, hneb, hevb, htagb, hcbH, _⟩
        have hneB1 : b ≠ 1#64 := by intro h; rw [h] at hevb; cases hevb
        simp [RoNameVal.lastPartEq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps
    | num pa naN haH =>
      rcases ha with ⟨hdra, pprea, pnata, hnea, heva, htaga, hcaH, _, hcnata, _, _, hnata⟩
      have hneA1 : a ≠ 1#64 := by intro h; rw [h] at heva; cases heva
      cases nb with
      | anon =>
        have hb1 : b = 1#64 := hb; subst hb1; simp [RoNameVal.lastPartEq] at hQ; sym => fsteps
      | str pb sb hbH =>
        rcases hb with ⟨hdrb, ppreb, pstrb, hneb, hevb, htagb, hcbH, _⟩
        have hneB1 : b ≠ 1#64 := by intro h; rw [h] at hevb; cases hevb
        simp [RoNameVal.lastPartEq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps
      | num pb nbN hbH =>
        rcases hb with ⟨hdrb, ppreb, pnatb, hneb, hevb, htagb, hcbH, _, hcnatb, _, _, hnatb⟩
        have hneB1 : b ≠ 1#64 := by intro h; rw [h] at hevb; cases hevb
        simp only [RoNameVal.lastPartEq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcnata) hm ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_ctor_get hGet (by rw [BitVec.add_assoc]; exact hcnatb) hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_nat_eq hNatEq hnata hnatb hm ?_
          fsteps

theorem wp_call_ro_name_last_part_eq {Γ : Env}
    (h : Γ.Has "lk_ro_name_last_part_eq" lkRoNameLastPartEqSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b : Arg Val i64} {na nb : RoNameVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoName m_ro a.val na) (hb : RoName m_ro b.val nb) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if na.lastPartEq nb then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_name_last_part_eq" (as := [i64, i64]) (bs := [i32]) (a, b, ()) k) m := by
  apply wp_call_of_spec; apply h; exact ⟨m_ro, na, nb, F, ha, hb, hm, hk⟩

theorem lk_ro_name_eq_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hHash : Γ.Has "lk_ro_name_hash" lkRoNameHashSpec)
    (hLast : Γ.Has "lk_ro_name_last_part_eq" lkRoNameLastPartEqSpec) :
    ∀ xs m Q X, lkRoNameEqSpec xs m Q X → Func.wp Γ lk_ro_name_eq.body xs m Q X := by
  dsimp [lk_ro_name_eq]
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X ⟨m_ro, na, nb, R, ha0, hb0, hm, hQ⟩
  unfold Func.wp lk_ro_name_eq_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
        steps.toNat ≤ 64 ∧ m' = m ∧
        ∃ nA nB : RoNameVal,
          RoName m_ro a nA ∧ RoName m_ro b nB ∧ (nA = nB ↔ na = nb) ∧
          nA.depth + steps.toNat ≤ na.depth ∧ nB.depth + steps.toNat ≤ nb.depth
      refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 64 - steps.toNat)
        (fun J hJ => ?_) (fun J (a, b, steps, ()) m' hInv ih => ?_)
      · exact hJ (a0, b0, 0#32, ()) m
          ⟨Nat.zero_le _, rfl, na, nb, ha0, hb0, Iff.rfl, by simp, by simp⟩
      · rcases hInv with ⟨hStLe, rfl, nA, nB, hA, hB, hIff, hdA, hdB⟩
        by_cases hStLt : steps.toNat < 64
        · have hult : steps.ult 64#32 = true := by unfold BitVec.ult; simpa using hStLt
          by_cases hab : a = b
          · subst hab
            have hEq : na = nb := hIff.mp (roName_det hA hB)
            sym =>
              fsteps
              · tactic => exact fun _ => hEq
              · tactic => exact fun _ _ => ⟨fun _ => hEq, fun _ => rfl⟩
              · tactic => exact Or.inr rfl
          · by_cases ha1 : a = 1#64
            · subst ha1
              have hne : nA ≠ nB := fun h => by
                subst h
                have hA1 : nA = .anon := by
                  cases nA with
                  | anon => rfl
                  | str _ _ _ => rcases hA with ⟨_, _, _, _, hev, _⟩; cases hev
                  | num _ _ _ => rcases hA with ⟨_, _, _, _, hev, _⟩; cases hev
                subst hA1; exact hab hB.symm
              have hne0 : na ≠ nb := fun h => hne (hIff.mpr h)
              sym =>
                fsteps
                · tactic => exact fun h => by cases h
                · tactic => exact fun _ _ => ⟨(fun h => by cases h), (fun h => absurd h hne0)⟩
                · tactic => exact Or.inl rfl
            · by_cases hb1 : b = 1#64
              · subst hb1
                have hne : nA ≠ nB := fun h => by
                  subst h
                  have hB1 : nA = .anon := by
                    cases nA with
                    | anon => rfl
                    | str _ _ _ => rcases hB with ⟨_, _, _, _, hev, _⟩; cases hev
                    | num _ _ _ => rcases hB with ⟨_, _, _, _, hev, _⟩; cases hev
                  subst hB1; exact hab hA
                have hne0 : na ≠ nb := fun h => hne (hIff.mpr h)
                sym =>
                  fsteps
                  · tactic => exact fun h => by cases h
                  · tactic => exact fun _ _ => ⟨(fun h => by cases h), (fun h => absurd h hne0)⟩
                  · tactic => exact Or.inl rfl
              · obtain ⟨hnea, heva⟩ := roName_isPtr_of_ne_anon hA ha1
                obtain ⟨hneb, hevb⟩ := roName_isPtr_of_ne_anon hB hb1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
                      ↓reduceIte]
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
                      ↓reduceIte]
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_name_hash hHash hA hm ?_
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_name_hash hHash hB hm ?_
                  ftactic =>
                    by_cases hHashEq : nA.hash = nB.hash
                    · rw [hHashEq]
                      sym =>
                        fsteps_nogrp
                        ftactic => refine wp_call_ro_name_last_part_eq hLast hA hB hm ?_
                        ftactic =>
                          by_cases hLastEq : nA.lastPartEq nB = true
                          · rw [hLastEq]; dsimp only
                            have hPre :
                                ∃ pA pB,
                                  RoCell64 m_ro (a + 8#64) pA ∧ RoCell64 m_ro (b + 8#64) pB ∧
                                  RoName m_ro pA nA.parent ∧ RoName m_ro pB nB.parent ∧
                                  nA.parent.depth + 1 = nA.depth ∧
                                  nB.parent.depth + 1 = nB.depth := by
                              cases nA with
                              | anon => exact absurd hA ha1
                              | str pa _ _ =>
                                rcases hA with ⟨_, pA, _, _, _, _, _, hcA, _, _, hpA, _⟩
                                cases nB with
                                | anon => exact absurd hB hb1
                                | str pb _ _ | num pb _ _ =>
                                  rcases hB with ⟨_, pB, _, _, _, _, _, hcB, _, _, hpB, _⟩
                                  exact ⟨pA, pB, hcA, hcB, hpA, hpB, rfl, rfl⟩
                              | num pa _ _ =>
                                rcases hA with ⟨_, pA, _, _, _, _, _, hcA, _, _, hpA, _⟩
                                cases nB with
                                | anon => exact absurd hB hb1
                                | str pb _ _ | num pb _ _ =>
                                  rcases hB with ⟨_, pB, _, _, _, _, _, hcB, _, _, hpB, _⟩
                                  exact ⟨pA, pB, hcA, hcB, hpA, hpB, rfl, rfl⟩
                            obtain ⟨pA, pB, hcA, hcB, hpA, hpB, hdaP, hdbP⟩ := hPre
                            sym =>
                              fsteps_nogrp
                              ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcA) hm ?_
                              fsteps_nogrp
                              ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcB) hm ?_
                              fsteps_nogrp
                              · tactic => bv_omega
                              · tactic =>
                                  have hnext : (steps + 1).toNat = steps.toNat + 1 := by bv_omega
                                  refine ⟨by omega, rfl, nA.parent, nB.parent, hpA, hpB, ?_,
                                    by omega, by omega⟩
                                  exact ⟨fun hp => hIff.mp
                                      (roName_eq_of_parent_hash_lastPart hp hHashEq hLastEq),
                                    fun heq => congrArg RoNameVal.parent (hIff.mpr heq)⟩
                          · have hLastF : nA.lastPartEq nB = false := Bool.eq_false_iff.mpr hLastEq
                            rw [hLastF]; dsimp only
                            have hne0 : na ≠ nb := fun h => by
                              have := hIff.mpr h; subst this
                              rw [roName_lastPartEq_refl] at hLastF; cases hLastF
                            sym =>
                              fsteps
                              · tactic => exact fun h => by cases h
                              · tactic =>
                                  exact fun _ _ => ⟨(fun h => by cases h), (fun h => absurd h hne0)⟩
                              · tactic => exact Or.inl rfl
                    · have hne0 : na ≠ nb := fun h =>
                        hHashEq (congrArg RoNameVal.hash (hIff.mpr h))
                      sym =>
                        fsteps
                        · tactic => exact fun h => by cases h
                        · tactic =>
                            exact fun _ _ => ⟨(fun h => by cases h), (fun h => absurd h hne0)⟩
                        · tactic => exact Or.inl rfl
        · have hult : steps.ult 64#32 = false := by unfold BitVec.ult; simp [hStLt]
          have hSt64 : steps.toNat = 64 := by omega
          by_cases hab : a = b
          · subst hab
            have hEq : na = nb := hIff.mp (roName_det hA hB)
            sym =>
              fsteps
              · tactic => exact fun _ => hEq
              · tactic => exact fun _ _ => ⟨fun _ => hEq, fun _ => rfl⟩
              · tactic => exact Or.inr rfl
          · sym =>
              fsteps
              · tactic => exact fun h => by cases h
              · tactic =>
                  intro hda64 hdb64
                  have hA0 := roName_depth_zero_anon (by omega : nA.depth = 0)
                  have hB0 := roName_depth_zero_anon (by omega : nB.depth = 0)
                  subst hA0; subst hB0; exact absurd (hA.trans hB.symm) hab
              · tactic => exact Or.inl rfl

theorem lk_ro_list_name_eq_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec) :
    ∀ xs m Q X, lkRoListNameEqSpec xs m Q X → Func.wp Γ lk_ro_list_name_eq.body xs m Q X := by
  dsimp [lk_ro_list_name_eq]
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X ⟨m_ro, la, lb, R, ha0, hb0, hm, hQ⟩
  unfold Func.wp lk_ro_list_name_eq_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
        steps.toNat ≤ 256 ∧ m' = m ∧
        ∃ lA lB : List RoNameVal,
          RoListName m_ro a lA ∧ RoListName m_ro b lB ∧ (lA = lB → la = lb)
      refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => ?_) (fun J (a, b, steps, ()) m' hInv ih => ?_)
      · exact hJ (a0, b0, 0#32, ()) m ⟨Nat.zero_le _, rfl, la, lb, ha0, hb0, id⟩
      · rcases hInv with ⟨hStLe, rfl, lA, lB, hA, hB, hImp⟩
        by_cases hStLt : steps.toNat < 256
        · have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hStLt
          by_cases hab : a = b
          · subst hab
            have hEq := hImp (roListName_det hA hB)
            sym =>
              fsteps
              · tactic => exact fun _ => hEq
              · tactic => exact Or.inr rfl
          · cases lA with
            | nil =>
              have ha1 : a = 1#64 := hA; subst ha1
              sym =>
                fsteps
                · tactic => exact fun h => by cases h
                · tactic => exact Or.inl rfl
            | cons haHd ta =>
              rcases hA with ⟨hdra, pHa, pTa, hnea, heva, htaga, hcaH, hcHa, hcTa, hHa, hTa⟩
              have hneA1 : a ≠ 1#64 := by intro h; rw [h] at heva; cases heva
              cases lB with
              | nil =>
                have hb1 : b = 1#64 := hB; subst hb1
                sym =>
                  fsteps
                  · tactic => exact fun h => by cases h
                  · tactic => exact Or.inl rfl
              | cons hbHd tb =>
                rcases hB with ⟨hdrb, pHb, pTb, hneb, hevb, htagb, hcbH, hcHb, hcTb, hHb, hTb⟩
                have hneB1 : b ≠ 1#64 := by intro h; rw [h] at hevb; cases hevb
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
                      ↓reduceIte]
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
                      ↓reduceIte]
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHa) hm ?_
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHb) hm ?_
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_name_eq hNameEq hHa hHb hm ?_
                    intro r hrEq _ hr01
                    rcases hr01 with rfl | rfl
                    · sym =>
                        fsteps
                        · tactic => exact fun h => by cases h
                        · tactic => exact Or.inl rfl
                    · have hHdEq := hrEq rfl; subst hHdEq
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_ro_ctor_get hGet
                            (by rw [BitVec.add_assoc]; exact hcTa) hm ?_
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_ro_ctor_get hGet
                            (by rw [BitVec.add_assoc]; exact hcTb) hm ?_
                        fsteps_nogrp
                        · tactic => bv_omega
                        · tactic =>
                            have hnext : (steps + 1).toNat = steps.toNat + 1 := by bv_omega
                            exact ⟨by omega, rfl, ta, tb, hTa, hTb, fun ht => hImp (congrArg _ ht)⟩
        · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp [hStLt]
          by_cases hab : a = b
          · subst hab
            have hEq := hImp (roListName_det hA hB)
            sym =>
              fsteps
              · tactic => exact fun _ => hEq
              · tactic => exact Or.inr rfl
          · sym =>
              fsteps
              · tactic => exact fun h => by cases h
              · tactic => exact Or.inl rfl

end

/-! ## 3. `lk_ro_level_eq_buf`, `lk_ro_list_level_eq_buf`, `lk_ro_lit_eq` -/

private structure lvlStackOk (m_ro : Mem 64) (la lb : RoLevelVal) (ws : List (BitVec 64))
    (sp : Nat) : Prop where
  hle : 2 * sp ≤ ws.length
  hvalid : ∀ k (_ : k < sp),
    ∃ u v : RoLevelVal,
      RoLevel m_ro (ws[2 * k]'(by omega)) u ∧ RoLevel m_ro (ws[2 * k + 1]'(by omega)) v
  hsound : (∀ k (_ : k < sp) u v,
      RoLevel m_ro (ws[2 * k]'(by omega)) u →
      RoLevel m_ro (ws[2 * k + 1]'(by omega)) v → u = v) → la = lb

private theorem lvlStackOk_pop_eq {m_ro : Mem 64} {la lb : RoLevelVal} {ws : List (BitVec 64)}
    {sp1 : Nat} {ux uy : RoLevelVal} (hok : lvlStackOk m_ro la lb ws (sp1 + 1))
    (hx : RoLevel m_ro (ws[2 * sp1]'(by have := hok.hle; omega)) ux)
    (hy : RoLevel m_ro (ws[2 * sp1 + 1]'(by have := hok.hle; omega)) uy) (heq : ux = uy) :
    lvlStackOk m_ro la lb ws sp1 := by
  rcases hok with ⟨hle, hvalid, hsound⟩
  refine ⟨by omega, fun k hk => hvalid k (by omega), fun hall => ?_⟩
  apply hsound; intro k hk u v hu hv
  by_cases hkl : k < sp1
  · exact hall k hkl u v hu hv
  · have hke : k = sp1 := by omega
    subst hke; exact (roLevel_det hu hx).trans (heq.trans (roLevel_det hv hy).symm)

private theorem lvlStackOk_push1 {m_ro : Mem 64} {la lb : RoLevelVal} {ws : List (BitVec 64)}
    {sp1 : Nat} {ux uy u1 v1 : RoLevelVal} {px py : BitVec 64}
    (hok : lvlStackOk m_ro la lb ws (sp1 + 1))
    (hx : RoLevel m_ro (ws[2 * sp1]'(by have := hok.hle; omega)) ux)
    (hy : RoLevel m_ro (ws[2 * sp1 + 1]'(by have := hok.hle; omega)) uy)
    (hu1 : RoLevel m_ro px u1) (hv1 : RoLevel m_ro py v1) (hstep : u1 = v1 → ux = uy) :
    lvlStackOk m_ro la lb ((ws.set (2 * sp1) px).set (2 * sp1 + 1) py) (sp1 + 1) := by
  rcases hok with ⟨hle, hvalid, hsound⟩
  have hset := ws_set_pair_get (ws := ws) (sp := sp1) (x := px) (y := py) (by omega)
  refine ⟨by rw [hset.1]; exact hle, ?_, ?_⟩
  · intro k hk
    by_cases hkl : k < sp1
    · obtain ⟨a0, a1⟩ := hset.2.2.2 k hkl
      obtain ⟨u, v, hu, hv⟩ := hvalid k (by omega)
      exact ⟨u, v, by rwa [a0], by rwa [a1]⟩
    · have hke : k = sp1 := by omega
      subst k; exact ⟨u1, v1, by simpa [hset.2.1] using hu1, by simpa [hset.2.2.1] using hv1⟩
  · intro hall; apply hsound; intro k hk u v hu hv
    by_cases hkl : k < sp1
    · obtain ⟨a0, a1⟩ := hset.2.2.2 k hkl
      exact hall k (by omega) u v (by rwa [a0]) (by rwa [a1])
    · have hke : k = sp1 := by omega
      subst k
      have hs1 := hall sp1 (by omega) u1 v1
        (by simpa [hset.2.1] using hu1) (by simpa [hset.2.2.1] using hv1)
      exact (roLevel_det hu hx).trans ((hstep hs1).trans (roLevel_det hv hy).symm)

private theorem lvlStackOk_push2 {m_ro : Mem 64} {la lb : RoLevelVal} {ws : List (BitVec 64)}
    {sp1 : Nat} {ux uy u1 v1 u2 v2 : RoLevelVal} {px1 py1 px2 py2 : BitVec 64}
    (hok : lvlStackOk m_ro la lb ws (sp1 + 1)) (hcap : 2 * (sp1 + 2) ≤ ws.length)
    (hx : RoLevel m_ro (ws[2 * sp1]'(by omega)) ux)
    (hy : RoLevel m_ro (ws[2 * sp1 + 1]'(by omega)) uy)
    (hu1 : RoLevel m_ro px1 u1) (hv1 : RoLevel m_ro py1 v1)
    (hu2 : RoLevel m_ro px2 u2) (hv2 : RoLevel m_ro py2 v2)
    (hstep : u1 = v1 → u2 = v2 → ux = uy) :
    let ws1 := (ws.set (2 * sp1) px1).set (2 * sp1 + 1) py1
    let ws2 := (ws1.set (2 * (sp1 + 1)) px2).set (2 * (sp1 + 1) + 1) py2
    lvlStackOk m_ro la lb ws2 (sp1 + 2) := by
  intro ws1 ws2; rcases hok with ⟨hle, hvalid, hsound⟩
  have hs1 := ws_set_pair_get (ws := ws) (sp := sp1) (x := px1) (y := py1) (by omega)
  have hs2 := ws_set_pair_get (ws := ws1) (sp := sp1 + 1) (x := px2) (y := py2)
    (by rw [hs1.1]; omega)
  refine ⟨by rw [hs2.1, hs1.1]; exact hcap, ?_, ?_⟩
  · intro k hk
    by_cases hk1 : k < sp1
    · obtain ⟨a0, a1⟩ := hs2.2.2.2 k (by omega)
      obtain ⟨b0, b1⟩ := hs1.2.2.2 k hk1
      obtain ⟨u, v, hu, hv⟩ := hvalid k (by omega)
      exact ⟨u, v, by rwa [a0, b0], by rwa [a1, b1]⟩
    · by_cases hk2 : k = sp1
      · subst k; obtain ⟨a0, a1⟩ := hs2.2.2.2 sp1 (by omega)
        exact ⟨u1, v1, by rw [a0]; simpa [ws1, hs1.2.1] using hu1,
          by rw [a1]; simpa [ws1, hs1.2.2.1] using hv1⟩
      · have hk3 : k = sp1 + 1 := by omega
        subst k
        exact ⟨u2, v2, by simpa [ws2, hs2.2.1] using hu2,
          by simpa [ws2, hs2.2.2.1] using hv2⟩
  · intro hall; apply hsound; intro k hk u v hu hv
    by_cases hk1 : k < sp1
    · obtain ⟨a0, a1⟩ := hs2.2.2.2 k (by omega)
      obtain ⟨b0, b1⟩ := hs1.2.2.2 k hk1
      exact hall k (by omega) u v (by rwa [a0, b0]) (by rwa [a1, b1])
    · have hkEq : k = sp1 := by omega
      subst k; obtain ⟨a0, a1⟩ := hs2.2.2.2 sp1 (by omega)
      have he1 := hall sp1 (by omega) u1 v1
        (by rw [a0]; simpa [ws1, hs1.2.1] using hu1)
        (by rw [a1]; simpa [ws1, hs1.2.2.1] using hv1)
      have he2 := hall (sp1 + 1) (by omega) u2 v2
        (by simpa [ws2, hs2.2.1] using hu2) (by simpa [ws2, hs2.2.2.1] using hv2)
      exact (roLevel_det hu hx).trans ((hstep he1 he2).trans (roLevel_det hv hy).symm)

private theorem roLevel_tag_info {m_ro : Mem 64} {x : BitVec 64} {u : RoLevelVal}
    (h : RoLevel m_ro x u) :
    ∃ tx : BitVec 32,
      (u = .zero ∧ x = 1#64 ∧ tx = 0#32) ∨
      (x ≠ 0#64 ∧ (x &&& 1#64) = 0#64 ∧ ∃ hdr, RoCell64 m_ro x hdr ∧ hdrTag hdr = tx) := by
  cases u with
  | zero => exact ⟨0#32, .inl ⟨rfl, h, rfl⟩⟩
  | succ _ =>
    rcases h with ⟨hd, _, hne, hev, ht, hc, _⟩; exact ⟨1#32, .inr ⟨hne, hev, hd, hc, ht⟩⟩
  | max _ _ =>
    rcases h with ⟨hd, _, _, hne, hev, ht, hc, _⟩; exact ⟨2#32, .inr ⟨hne, hev, hd, hc, ht⟩⟩
  | imax _ _ =>
    rcases h with ⟨hd, _, _, hne, hev, ht, hc, _⟩; exact ⟨3#32, .inr ⟨hne, hev, hd, hc, ht⟩⟩
  | param _ =>
    rcases h with ⟨hd, _, hne, hev, ht, hc, _⟩; exact ⟨4#32, .inr ⟨hne, hev, hd, hc, ht⟩⟩
  | mvar _ =>
    rcases h with ⟨hd, _, hne, hev, ht, hc, _⟩; exact ⟨5#32, .inr ⟨hne, hev, hd, hc, ht⟩⟩

private def roLevelTag : RoLevelVal → BitVec 32
  | .zero => 0#32
  | .succ _ => 1#32
  | .max _ _ => 2#32
  | .imax _ _ => 3#32
  | .param _ => 4#32
  | .mvar _ => 5#32

private theorem roLevel_hdrTag_eq {m_ro : Mem 64} {x hdr : BitVec 64} {u : RoLevelVal}
    (hu : RoLevel m_ro x u) (hc : RoCell64 m_ro x hdr) (hev : (x &&& 1#64) = 0#64) :
    hdrTag hdr = roLevelTag u := by
  cases u with
  | zero => rw [hu] at hev; cases hev
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨hd, _, _, _, ht, hc', _⟩; rw [roCell64_det hc hc', ht]; rfl
  | max _ _ | imax _ _ =>
    rcases hu with ⟨hd, _, _, _, _, ht, hc', _⟩; rw [roCell64_det hc hc', ht]; rfl

private theorem roLevel_succ_match {m_ro : Mem 64} {x y : BitVec 64} {ux uy : RoLevelVal}
    (hx : RoLevel m_ro x ux) (hy : RoLevel m_ro y uy)
    (htag : roLevelTag ux = roLevelTag uy) (h1 : roLevelTag ux = 1#32) :
    ∃ (px0 py0 : BitVec 64) (u1 v1 : RoLevelVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (y + 8#64) py0 ∧
      RoLevel m_ro px0 u1 ∧ RoLevel m_ro py0 v1 ∧ (u1 = v1 → ux = uy) := by
  cases ux <;> cases uy <;> simp [roLevelTag] at htag h1
  rcases hx with ⟨_, px0, _, _, _, _, hxc0, hxu1⟩
  rcases hy with ⟨_, py0, _, _, _, _, hyc0, hyv1⟩
  exact ⟨px0, py0, _, _, hxc0, hyc0, hxu1, hyv1, fun h => by rw [h]⟩

private theorem roLevel_tag_cases {u : RoLevelVal} (h0 : roLevelTag u ≠ 0#32) :
    roLevelTag u = 1#32 ∨ (roLevelTag u = 2#32 ∨ roLevelTag u = 3#32) ∨
      (roLevelTag u = 4#32 ∨ roLevelTag u = 5#32) := by
  cases u <;> simp [roLevelTag] at h0 ⊢

private theorem roLevel_bin_match {m_ro : Mem 64} {x y : BitVec 64} {ux uy : RoLevelVal}
    (hx : RoLevel m_ro x ux) (hy : RoLevel m_ro y uy)
    (htag : roLevelTag ux = roLevelTag uy)
    (h23 : roLevelTag ux = 2#32 ∨ roLevelTag ux = 3#32) :
    ∃ (px0 px1 py0 py1 : BitVec 64) (u1 u2 v1 v2 : RoLevelVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (x + 16#64) px1 ∧
      RoCell64 m_ro (y + 8#64) py0 ∧ RoCell64 m_ro (y + 16#64) py1 ∧
      RoLevel m_ro px0 u1 ∧ RoLevel m_ro px1 u2 ∧
      RoLevel m_ro py0 v1 ∧ RoLevel m_ro py1 v2 ∧
      (u1 = v1 → u2 = v2 → ux = uy) := by
  cases ux <;> cases uy <;> simp [roLevelTag] at htag h23
  · rcases hx with ⟨_, px0, px1, _, _, _, _, hxc0, hxc1, hxu1, hxu2⟩
    rcases hy with ⟨_, py0, py1, _, _, _, _, hyc0, hyc1, hyv1, hyv2⟩
    exact ⟨px0, px1, py0, py1, _, _, _, _, hxc0, hxc1, hyc0, hyc1, hxu1, hxu2, hyv1, hyv2,
      fun h1 h2 => by rw [h1, h2]⟩
  · rcases hx with ⟨_, px0, px1, _, _, _, _, hxc0, hxc1, hxu1, hxu2⟩
    rcases hy with ⟨_, py0, py1, _, _, _, _, hyc0, hyc1, hyv1, hyv2⟩
    exact ⟨px0, px1, py0, py1, _, _, _, _, hxc0, hxc1, hyc0, hyc1, hxu1, hxu2, hyv1, hyv2,
      fun h1 h2 => by rw [h1, h2]⟩

private theorem roLevel_name_match {m_ro : Mem 64} {x y : BitVec 64} {ux uy : RoLevelVal}
    (hx : RoLevel m_ro x ux) (hy : RoLevel m_ro y uy)
    (htag : roLevelTag ux = roLevelTag uy)
    (h45 : roLevelTag ux = 4#32 ∨ roLevelTag ux = 5#32) :
    ∃ (px0 py0 : BitVec 64) (nx ny : RoNameVal),
      RoCell64 m_ro (x + 8#64) px0 ∧ RoCell64 m_ro (y + 8#64) py0 ∧
      RoName m_ro px0 nx ∧ RoName m_ro py0 ny ∧ (nx = ny → ux = uy) := by
  cases ux <;> cases uy <;> simp [roLevelTag] at htag h45
  · rcases hx with ⟨_, px0, _, _, _, _, hxc0, hxnm⟩
    rcases hy with ⟨_, py0, _, _, _, _, hyc0, hynm⟩
    exact ⟨px0, py0, _, _, hxc0, hyc0, hxnm, hynm, fun h => by rw [h]⟩
  · rcases hx with ⟨_, px0, _, _, _, _, hxc0, hxnm⟩
    rcases hy with ⟨_, py0, _, _, _, _, hyc0, hynm⟩
    exact ⟨px0, py0, _, _, hxc0, hyc0, hxnm, hynm, fun h => by rw [h]⟩

private theorem wp_call_ro_obj_tag_level {Γ : Env}
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {x : Arg Val i64} {u : RoLevelVal} {tx : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (htx : (u = .zero ∧ x.val = 1#64 ∧ tx = 0#32) ∨
      (x.val ≠ 0#64 ∧ (x.val &&& 1#64) = 0#64 ∧ ∃ hdr, RoCell64 m_ro x.val hdr ∧ hdrTag hdr = tx))
    (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k (tx, ())) m) :
    wp Γ Q X (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (x, ()) k) m := by
  rcases htx with ⟨_, hx1, rfl⟩ | ⟨hne, hev, _, hc, ht⟩
  · apply wp_call_ro_obj_tag_scalar hTag (by rw [hx1]; decide)
    simpa [hx1] using hk
  · refine wp_call_ro_obj_tag_ptr hTag hne hev hc hm ?_
    rwa [ht]

private theorem wp_or_cmp_jump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {Js : Cont []} {v c1 c2 : BitVec 32} {hm : Ty.bool = (Ty.bits 32).mask}
    {k : Expr Val Cont rs} (hv : v = c1 ∨ v = c2) (hJs : Js PUnit.unit m) :
    wp Γ Q X
      (.let_ { sig := [Ty.bits 32, Ty.bits 32], code := .cmp .eq (Ty.bits 32) .bool hm,
               args := (.var v, .imm c1, ()) } fun p =>
        .jnz (.var p.fst) (.jump Js ())
          (.let_ { sig := [Ty.bits 32, Ty.bits 32], code := .cmp .eq (Ty.bits 32) .bool hm,
                   args := (.var v, .imm c2, ()) } fun p =>
            .jnz (.var p.fst) (.jump Js ()) k)) m := by
  apply wp_let_cmp _ _ hm _ _ _ rfl
  rw [wp_jnz]
  rcases hv with hvc1 | hvc2
  · subst hvc1
    refine ⟨fun _ => by rw [wp_jump]; exact hJs, fun hf => ?_⟩
    exfalso; simp [liftCmp, CmpOp.evalBits, cast_eq] at hf
  · refine ⟨fun _ => by rw [wp_jump]; exact hJs, fun _ => ?_⟩
    apply wp_let_cmp _ _ hm _ _ _ rfl
    rw [wp_jnz]
    refine ⟨fun _ => by rw [wp_jump]; exact hJs, fun hf => ?_⟩
    exfalso; simp [liftCmp, CmpOp.evalBits, cast_eq, hvc2] at hf

public section

theorem lk_ro_level_eq_buf_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec) :
    ∀ xs m Q X, lkRoLevelEqBufSpec xs m Q X → Func.wp Γ lk_ro_level_eq_buf.body xs m Q X := by
  dsimp [lk_ro_level_eq_buf]
  rintro ⟨a, b, stkPtr, cap, maxSteps, ⟨⟩⟩ m Q X
    ⟨m_ro, la, lb, ws, R, ha, hb, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_level_eq_buf_body
  by_cases hab : a = b
  · subst hab; have hEq := roLevel_det ha hb
    sym => fsteps; ftactic => exact hQ 1#32 ws m rfl (fun _ => hEq) (Or.inr rfl) hm
  · by_cases hstk0 : stkPtr = 0#64
    · subst hstk0
      sym => fsteps; ftactic => exact hQ 0#32 ws m rfl (fun h => by cases h) (Or.inl rfl) hm
    · by_cases hcap0 : cap = 0#64
      · subst hcap0
        sym => fsteps; ftactic => exact hQ 0#32 ws m rfl (fun h => by cases h) (Or.inl rfl) hm
      · have hcapPos : 0 < cap.toNat := by
          cases h : cap.toNat with
          | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hcap0
          | succ _ => exact Nat.succ_pos _
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m1 pk1 hpk1 hpk1L hm1 m2 pk2 hpk2 hpk2L hm2
            let ws0 := (ws.set 0 a).set 1 b
            have hm2' : (Eq m_ro ⋆ (array64 stkPtr ws0 ⋆ R)) m2 := by
              rw [hpk2, hpk1] at hm2; exact hm2
            let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (sp, steps, ()) m' =>
              sp.toNat ≤ cap.toNat ∧ steps.toNat ≤ maxSteps.toNat ∧
              ∃ ws' : List (BitVec 64),
                ws'.length = ws.length ∧ (Eq m_ro ⋆ (array64 stkPtr ws' ⋆ R)) m' ∧
                lvlStackOk m_ro la lb ws' sp.toNat
            refine wp_loop_inv Inv (fun (_, steps, ()) _ => maxSteps.toNat - steps.toNat)
              (fun J hJ => ?_) (fun J (sp, steps, ()) m' hInv ih => ?_)
            · have h01 := ws_set_pair_get (ws := ws) (sp := 0) (x := a) (y := b) (by omega)
              refine hJ (1#64, 0#64, ()) m2 ⟨by simp; omega, Nat.zero_le _, ws0, h01.1, hm2',
                ⟨by rw [h01.1]; simp; omega, ?_, ?_⟩⟩
              · intro k hk; have hk0 : k = 0 := by simp at hk; omega
                subst hk0; exact ⟨la, lb, by simpa [ws0, h01.2.1] using ha,
                  by simpa [ws0, h01.2.2.1] using hb⟩
              · intro hall; exact hall 0 (by simp) la lb
                  (by simpa [ws0, h01.2.1] using ha) (by simpa [ws0, h01.2.2.1] using hb)
            · rcases hInv with ⟨hspLe, hstLe, ws', hws'L, hm', hOk⟩
              clear hm2' ws0 hm2 hpk2L hpk2 pk2 m2 hm1 hpk1L hpk1 pk1 m1 hm ha hb hab
                hstk0 hcap0 hcapPos
              by_cases hspPos : 0 < sp.toNat
              · have hgtSp : (0#64 : BitVec 64).ult sp = true := by
                  unfold BitVec.ult; simpa using hspPos
                by_cases hstDone : maxSteps.toNat ≤ steps.toNat
                · have hgeSt : steps.ult maxSteps = false := by
                    unfold BitVec.ult; simp [hstDone]
                  sym =>
                    fsteps
                    ftactic =>
                      exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) (by sep_ac hm')
                · have hgeSt : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
                  let sp1 := sp - 1#64
                  have hsp1Nat : sp1.toNat = sp.toNat - 1 := by
                    dsimp only [sp1]; bv_omega
                  have hstNext : (steps + 1 : BitVec 64).toNat = steps.toNat + 1 := by
                    bv_omega
                  have hOk1 : lvlStackOk m_ro la lb ws' (sp1.toNat + 1) := by
                    rwa [show sp1.toNat + 1 = sp.toNat by omega]
                  have hi0 := bv64_pair_idx0 (sp := sp1) (by omega)
                  have hi1 := bv64_pair_idx1 (sp := sp1) (by omega)
                  have hi0' := bv64_pair_idx0' (sp := sp1) (by omega)
                  have hi1' := bv64_pair_idx1' (sp := sp1) (by omega)
                  obtain ⟨ux, uy, hxL, hyL⟩ := hOk1.hvalid sp1.toNat (by omega)
                  sym =>
                    fsteps_nogrp
                    · tactic => simp only [hstNext]; omega
                    · tactic =>
                        have hxy' : ws'[2 * sp1.toNat]'(by omega) =
                            ws'[2 * sp1.toNat + 1]'(by omega) := by
                          simpa only [sp1, hi0, hi1] using hc
                        have huxy := roLevel_det hxL (hxy' ▸ hyL)
                        exact ⟨by bv_omega, by omega, ws', hws'L, hm',
                          lvlStackOk_pop_eq hOk1 hxL hyL huxy⟩
                    · ftactic =>
                        simp only [show ((sp - 1#64) <<< 1 * 8#64).toNat / 8 =
                              2 * sp1.toNat from hi0',
                            show (((sp - 1#64) <<< 1 + 1#64) * 8#64).toNat / 8 =
                              2 * sp1.toNat + 1 from hi1']
                        obtain ⟨tx, htx⟩ := roLevel_tag_info hxL
                        obtain ⟨ty, hty⟩ := roLevel_tag_info hyL
                        rcases htx with ⟨hux0, hx1, _⟩ | ⟨hxne, hxev, hdrx, hcx, _⟩
                        · subst hux0
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_call_ro_is_ptr hIsPtr
                              rw [hx1]
                              simp only [Arg.val]
                            fsteps
                            ftactic =>
                              exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl)
                                (by sep_ac hm')
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_ro_is_ptr hIsPtr
                              simp only [Arg.val, bne_iff_ne.mpr hxne, hxev, beq_self_eq_true,
                                Bool.and_self, ↓reduceIte]
                            fsteps_nogrp
                            ftactic =>
                              rcases hty with ⟨huy0, hy1, _⟩ | ⟨hyne, hyev, hdry, hcy, _⟩
                              · subst huy0
                                sym =>
                                  fsteps
                                  ftactic =>
                                    apply wp_call_ro_is_ptr hIsPtr
                                    rw [hy1]
                                    simp only [Arg.val]
                                  fsteps
                                  ftactic =>
                                    exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl)
                                      (by sep_ac hm')
                              · have htx' := roLevel_hdrTag_eq hxL hcx hxev
                                have hty' := roLevel_hdrTag_eq hyL hcy hyev
                                have hxNotZero : roLevelTag ux ≠ 0#32 := by
                                  cases ux <;> simp [roLevelTag]
                                  rw [hxL] at hxev; cases hxev
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_ro_is_ptr hIsPtr
                                    simp only [Arg.val, bne_iff_ne.mpr hyne, hyev, beq_self_eq_true,
                                      Bool.and_self, ↓reduceIte]
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_call_ro_obj_tag_ptr hTag hxne hxev hcx hm' ?_
                                    rw [htx']
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_call_ro_obj_tag_ptr hTag hyne hyev hcy hm' ?_
                                    rw [hty']
                                  fsteps_nogrp
                                  · tactic =>
                                      exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl)
                                        (by sep_ac hm')
                                  · ftactic =>
                                      rename_i htagNeg
                                      have htag : roLevelTag ux = roLevelTag uy := by
                                        simpa using htagNeg
                                      rcases roLevel_tag_cases hxNotZero with h1 | h23 | h45
                                      · rw [h1]
                                        have hltCap : sp1.ult cap = true := by
                                          unfold BitVec.ult; simp; omega
                                        obtain ⟨px0, py0, u1, v1, hxc0, hyc0, hu1, hv1,
                                          hstep⟩ := roLevel_succ_match hxL hyL htag h1
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            refine wp_call_ro_ctor_get hGet (v := px0) ?_ hm' ?_
                                            · simpa using hxc0
                                          fsteps
                                          ftactic =>
                                            rename_i ms1 ps1 hps1 hps1L hm1
                                            refine wp_call_ro_ctor_get hGet (v := py0) ?_ hm1 ?_
                                            · simpa using hyc0
                                          fsteps
                                          · tactic =>
                                              simp only [hstNext]
                                              omega
                                          · tactic =>
                                              rename_i ms1 ps1 hps1 hps1L hm1
                                                ms2 ps2 hps2 hps2L hm2
                                              let ws1 := (ws'.set (2 * sp1.toNat) px0).set
                                                (2 * sp1.toNat + 1) py0
                                              have hws1L : ws1.length = ws.length := by
                                                simp [ws1, hws'L]
                                              rw [hi1'] at hps2
                                              rw [hps1, hi0'] at hps2
                                              have hm1' :
                                                  (Eq m_ro ⋆ (array64 stkPtr ws1 ⋆ R)) ms2 := by
                                                simpa only [hps2] using hm2
                                              have hsp1'' : (sp - 1 + 1 : BitVec 64).toNat =
                                                  sp1.toNat + 1 := by
                                                change (sp1 + 1#64).toNat = sp1.toNat + 1
                                                bv_omega
                                              refine ⟨by rw [hsp1'']; omega,
                                                by rw [hstNext]; omega, ws1, hws1L, hm1', ?_⟩
                                              simpa only [hsp1''] using
                                                lvlStackOk_push1 hOk1 hxL hyL hu1 hv1 hstep
                                      · have hnot1 : (roLevelTag ux == 1#32) = false := by
                                          rcases h23 with h | h <;> rw [h] <;> decide
                                        sym =>
                                          fstep
                                          ftactic => revert hJ J; intro Jc hJc
                                          fsteps_nogrp
                                          fstep
                                          ftactic => revert hJ J; intro J2 hJ2
                                          fstep
                                          ftactic =>
                                            revert hJ J; intro Js1 hJs1
                                            have hRet23 : Js1 PUnit.unit m' := by
                                              apply hJs1 PUnit.unit m'
                                              by_cases hCap2 : cap.toNat < sp1.toNat + 2
                                              · have hgtCap2 : cap.ult (sp1 + 2#64) = true := by
                                                  unfold BitVec.ult
                                                  have hsp2Nat :
                                                      (sp1 + 2#64).toNat = sp1.toNat + 2 := by
                                                    bv_omega
                                                  simpa [hsp2Nat] using hCap2
                                                sym =>
                                                  fsteps
                                                  ftactic =>
                                                    exact hQ 0#32 ws' m' hws'L (fun h => by cases h)
                                                      (Or.inl rfl) (by sep_ac hm')
                                              · have hleCap2 : cap.ult (sp1 + 2#64) = false := by
                                                  unfold BitVec.ult
                                                  have hsp2Nat :
                                                      (sp1 + 2#64).toNat = sp1.toNat + 2 := by
                                                    bv_omega
                                                  simp [hsp2Nat]; omega
                                                obtain ⟨px0, px1, py0, py1, u1, u2, v1, v2,
                                                  hxc0, hxc1, hyc0, hyc1, hu1, hu2, hv1, hv2,
                                                  hstep⟩ := roLevel_bin_match hxL hyL htag h23
                                                sym =>
                                                  fsteps
                                                  ftactic =>
                                                    refine wp_call_ro_ctor_get hGet (v := px0) ?_
                                                      hm' ?_
                                                    · simpa using hxc0
                                                  fsteps
                                                  ftactic =>
                                                    rename_i ms1 ps1 hps1 hps1L hm1
                                                    refine wp_call_ro_ctor_get hGet (v := py0) ?_
                                                      hm1 ?_
                                                    · simpa using hyc0
                                                  fsteps
                                                  ftactic =>
                                                    rename_i ms1 ps1 hps1 hps1L hm1
                                                      ms2 ps2 hps2 hps2L hm2
                                                    sym =>
                                                      fsteps
                                                      ftactic =>
                                                        refine wp_call_ro_ctor_get hGet (v := px1)
                                                          ?_ hm2 ?_
                                                        · rw [BitVec.add_assoc]; exact hxc1
                                                      fsteps
                                                      ftactic =>
                                                        rename_i ms3 ps3 hps3 hps3L hm3
                                                        sym =>
                                                          fsteps
                                                          ftactic =>
                                                            refine wp_call_ro_ctor_get hGet
                                                              (v := py1) ?_ hm3 ?_
                                                            · rw [BitVec.add_assoc]; exact hyc1
                                                          fsteps
                                                          · tactic => simp only [hstNext]; omega
                                                          · tactic =>
                                                              rename_i ms4 ps4 hps4 hps4L hm4
                                                              let ws1 :=
                                                                (ws'.set (2 * sp1.toNat) px0).set
                                                                  (2 * sp1.toNat + 1) py0
                                                              let ws2 :=
                                                                (ws1.set (2 * (sp1.toNat + 1))
                                                                  px1).set
                                                                  (2 * (sp1.toNat + 1) + 1) py1
                                                              have hws2L :
                                                                  ws2.length = ws.length := by
                                                                simp [ws2, ws1, hws'L]
                                                              have h3'' :
                                                                  (((sp1 + 1#64) <<< 1 *
                                                                    8#64).toNat / 8) =
                                                                  2 * (sp1.toNat + 1) := by bv_omega
                                                              have h4'' :
                                                                  ((((sp1 + 1#64) <<< 1 + 1#64) *
                                                                    8#64).toNat / 8) =
                                                                  2 * (sp1.toNat + 1) + 1 := by
                                                                bv_omega
                                                              rw [hps3, hps2, hps1] at hps4
                                                              rw [hi0', hi1'] at hps4
                                                              rw [h3'', h4''] at hps4
                                                              have hm2' :
                                                                  (Eq m_ro ⋆
                                                                    (array64 stkPtr ws2 ⋆ R))
                                                                    ms4 := by
                                                                simpa only [hps4] using hm4
                                                              have hsp2Nat :
                                                                  (sp - 1 + 1 + 1 :
                                                                    BitVec 64).toNat =
                                                                  sp1.toNat + 2 := by
                                                                change
                                                                  (sp1 + 1#64 + 1#64).toNat =
                                                                  sp1.toNat + 2
                                                                bv_omega
                                                              refine ⟨by rw [hsp2Nat]; omega,
                                                                by rw [hstNext]; omega, ws2, hws2L,
                                                                hm2', ?_⟩
                                                              simpa only [hsp2Nat] using
                                                                lvlStackOk_push2 hOk1 (by omega) hxL
                                                                  hyL hu1 hv1 hu2 hv2 hstep
                                            dsimp only
                                            exact wp_or_cmp_jump h23 hRet23
                                      · have hnot1 : (roLevelTag ux == 1#32) = false := by
                                          rcases h45 with h | h <;> rw [h] <;> decide
                                        have hnot2 : (roLevelTag ux == 2#32) = false := by
                                          rcases h45 with h | h <;> rw [h] <;> decide
                                        have hnot3 : (roLevelTag ux == 3#32) = false := by
                                          rcases h45 with h | h <;> rw [h] <;> decide
                                        sym =>
                                          fstep
                                          ftactic => revert hJ J; intro Jc hJc
                                          fsteps_nogrp
                                          fstep
                                          ftactic => revert hJ J; intro J2 hJ2
                                          fstep
                                          ftactic => revert hJ J; intro J23 hJ23
                                          fsteps_nogrp
                                          fstep
                                          ftactic =>
                                            revert hJ J; intro Js2 hJs2
                                            have hRet45 : Js2 PUnit.unit m' := by
                                              apply hJs2 PUnit.unit m'
                                              obtain ⟨px0, py0, nx, ny, hxc0, hyc0, hnx, hny,
                                                hstep⟩ := roLevel_name_match hxL hyL htag h45
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  refine wp_call_ro_ctor_get hGet (v := px0) ?_
                                                    hm' ?_
                                                  · simpa using hxc0
                                                fsteps
                                                ftactic =>
                                                  refine wp_call_ro_ctor_get hGet (v := py0) ?_
                                                    hm' ?_
                                                  · simpa using hyc0
                                                fsteps
                                                ftactic =>
                                                  refine wp_call_ro_name_eq hNameEq hnx hny hm' ?_
                                                  intro r hrEq _ hr01
                                                  rcases hr01 with rfl | rfl
                                                  · sym =>
                                                      fsteps
                                                      ftactic =>
                                                        exact hQ 0#32 ws' m' hws'L
                                                          (fun h => by cases h) (Or.inl rfl)
                                                          (by sep_ac hm')
                                                  · have huvEq := hstep (hrEq rfl)
                                                    sym =>
                                                      fsteps
                                                      · tactic => simp only [hstNext]; omega
                                                      · tactic =>
                                                          have hsp1' :
                                                              (sp - 1 : BitVec 64).toNat =
                                                              sp1.toNat := rfl
                                                          refine ⟨by rw [hsp1']; omega,
                                                            by rw [hstNext]; omega, ws', hws'L, hm',
                                                            lvlStackOk_pop_eq hOk1 hxL hyL huvEq⟩
                                            dsimp only
                                            exact wp_or_cmp_jump h45 hRet45
              · have hgtSp : (0#64 : BitVec 64).ult sp = false := by
                  unfold BitVec.ult; simp [hspPos]
                have hsp0 : sp.toNat = 0 := by omega
                have hEq : la = lb := hOk.hsound (fun _ hk => absurd hk (by omega))
                sym =>
                  fsteps
                  ftactic =>
                    exact hQ 1#32 ws' m' hws'L (fun _ => hEq) (Or.inr rfl) (by sep_ac hm')

theorem wp_call_ro_level_eq_buf {Γ : Env}
    (h : Γ.Has "lk_ro_level_eq_buf" lkRoLevelEqBufSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b stk cap ms : Arg Val i64} {la lb : RoLevelVal} {ws : List (BitVec 64)}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoLevel m_ro a.val la) (hb : RoLevel m_ro b.val lb)
    (hwsL : ws.length = 2 * cap.val.toNat) (hcap : 16 * cap.val.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ array64 stk.val ws ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length → (r = 1#32 → la = lb) → (r = 0#32 ∨ r = 1#32) →
      (Eq m_ro ⋆ array64 stk.val ws' ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_level_eq_buf" (as := [i64, i64, i64, i64, i64]) (bs := [i32])
      (a, b, stk, cap, ms, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, la, lb, ws, F, ha, hb, hwsL, hcap, hm, hk⟩

theorem lk_ro_list_level_eq_buf_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hLvlEq : Γ.Has "lk_ro_level_eq_buf" lkRoLevelEqBufSpec) :
    ∀ xs m Q X, lkRoListLevelEqBufSpec xs m Q X →
      Func.wp Γ lk_ro_list_level_eq_buf.body xs m Q X := by
  dsimp [lk_ro_list_level_eq_buf]
  rintro ⟨a0, b0, stkPtr, cap, maxSteps, ⟨⟩⟩ m Q X
    ⟨m_ro, la, lb, ws, R, ha0, hb0, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_list_level_eq_buf_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
        steps.toNat ≤ 256 ∧
        ∃ (ws' : List (BitVec 64)) (lA lB : List RoLevelVal),
          ws'.length = ws.length ∧ (Eq m_ro ⋆ array64 stkPtr ws' ⋆ R) m' ∧
          RoListLevel m_ro a lA ∧ RoListLevel m_ro b lB ∧ (lA = lB → la = lb)
      refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => ?_) (fun J (a, b, steps, ()) m' hInv ih => ?_)
      · exact hJ (a0, b0, 0#32, ()) m ⟨Nat.zero_le _, ws, la, lb, rfl, hm, ha0, hb0, id⟩
      · rcases hInv with ⟨hStLe, ws', lA, lB, hws'L, hm', hA, hB, hImp⟩
        by_cases hStLt : steps.toNat < 256
        · have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hStLt
          by_cases hab : a = b
          · subst hab; have hEq := hImp (roListLevel_det hA hB)
            sym => fsteps; ftactic => exact hQ 1#32 ws' m' hws'L (fun _ => hEq) (Or.inr rfl) hm'
          · cases lA with
            | nil =>
              have ha1 : a = 1#64 := hA; subst ha1
              sym =>
                fsteps
                ftactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'
            | cons haHd ta =>
              rcases hA with ⟨hdra, pHa, pTa, hnea, heva, htaga, hcaH, hcHa, hcTa, hHa, hTa⟩
              have hneA1 : a ≠ 1#64 := by intro h; rw [h] at heva; cases heva
              cases lB with
              | nil =>
                have hb1 : b = 1#64 := hB; subst hb1
                sym =>
                  fsteps
                  ftactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'
              | cons hbHd tb =>
                rcases hB with ⟨hdrb, pHb, pTb, hneb, hevb, htagb, hcbH, hcHb, hcTb, hHb, hTb⟩
                have hneB1 : b ≠ 1#64 := by intro h; rw [h] at hevb; cases hevb
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
                      ↓reduceIte]
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_ro_is_ptr hIsPtr
                    simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
                      ↓reduceIte]
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH
                      (F := array64 stkPtr ws' ⋆ R) (by sep_ac hm') ?_
                    rw [htaga]
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH
                      (F := array64 stkPtr ws' ⋆ R) (by sep_ac hm') ?_
                    rw [htagb]
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_ctor_get hGet (by simpa using hcHa)
                      (F := array64 stkPtr ws' ⋆ R) (by sep_ac hm') ?_
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_ctor_get hGet (by simpa using hcHb)
                      (F := array64 stkPtr ws' ⋆ R) (by sep_ac hm') ?_
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_level_eq_buf hLvlEq hHa hHb (hws'L.trans hwsL) hcap16 hm' ?_
                    intro r ws1 m1 hws1L hrEq hr01 hm1
                    rcases hr01 with rfl | rfl
                    · sym =>
                        fsteps
                        ftactic =>
                          exact hQ 0#32 ws1 m1 (hws1L.trans hws'L) (fun h => by cases h)
                            (Or.inl rfl) hm1
                    · have hHdEq := hrEq rfl; subst hHdEq
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_ro_ctor_get hGet
                            (by rw [BitVec.add_assoc]; exact hcTa)
                            (F := array64 stkPtr ws1 ⋆ R) (by sep_ac hm1) ?_
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_ro_ctor_get hGet
                            (by rw [BitVec.add_assoc]; exact hcTb)
                            (F := array64 stkPtr ws1 ⋆ R) (by sep_ac hm1) ?_
                        fsteps_nogrp
                        · tactic => bv_omega
                        · tactic =>
                            have hnext : (steps + 1).toNat = steps.toNat + 1 := by bv_omega
                            exact ⟨by omega, ws1, ta, tb, hws1L.trans hws'L, hm1, hTa, hTb,
                              fun ht => hImp (congrArg _ ht)⟩
        · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp [hStLt]
          by_cases hab : a = b
          · subst hab; have hEq := hImp (roListLevel_det hA hB)
            sym => fsteps; ftactic => exact hQ 1#32 ws' m' hws'L (fun _ => hEq) (Or.inr rfl) hm'
          · sym =>
              fsteps
              ftactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'

theorem wp_call_ro_list_level_eq_buf {Γ : Env}
    (h : Γ.Has "lk_ro_list_level_eq_buf" lkRoListLevelEqBufSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b stk cap ms : Arg Val i64} {la lb : List RoLevelVal} {ws : List (BitVec 64)}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoListLevel m_ro a.val la) (hb : RoListLevel m_ro b.val lb)
    (hwsL : ws.length = 2 * cap.val.toNat) (hcap : 16 * cap.val.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ array64 stk.val ws ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length → (r = 1#32 → la = lb) → (r = 0#32 ∨ r = 1#32) →
      (Eq m_ro ⋆ array64 stk.val ws' ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_list_level_eq_buf" (as := [i64, i64, i64, i64, i64]) (bs := [i32])
      (a, b, stk, cap, ms, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, la, lb, ws, F, ha, hb, hwsL, hcap, hm, hk⟩

theorem lk_ro_lit_eq_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    (hStrEq : Γ.Has "lk_ro_string_eq" lkRoStringEqSpec) :
    ∀ xs m Q X, lkRoLitEqSpec xs m Q X → Func.wp Γ lk_ro_lit_eq.body xs m Q X := by
  dsimp [lk_ro_lit_eq]
  rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨m_ro, la, lb, R, ha, hb, hm, hQ⟩
  unfold Func.wp lk_ro_lit_eq_body
  by_cases hab : a = b
  · subst hab; rw [roLit_det ha hb] at hQ; simp only [beq_self_eq_true, ↓reduceIte] at hQ
    sym => fsteps
  · cases la with
    | natVal na =>
      rcases ha with ⟨hdra, pa, hnea, heva, htaga, hcaH, hca0, hna⟩
      cases lb with
      | natVal nb =>
        rcases hb with ⟨hdrb, pb, hneb, hevb, htagb, hcbH, hcb0, hnb⟩
        have hbeq : (RoLitVal.natVal na == RoLitVal.natVal nb) = (na == nb) := by
          by_cases h : na = nb <;> simp [BEq.beq, h]
        rw [hbeq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hca0) hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcb0) hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_nat_eq hNatEq hna hnb hm ?_
          fsteps
      | strVal sb =>
        rcases hb with ⟨hdrb, pb, hneb, hevb, htagb, hcbH, _⟩
        have hbeq : (RoLitVal.natVal na == RoLitVal.strVal sb) = false := by simp [BEq.beq]
        rw [hbeq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps
    | strVal sa =>
      rcases ha with ⟨hdra, pa, hnea, heva, htaga, hcaH, hca0, hsa⟩
      cases lb with
      | natVal nb =>
        rcases hb with ⟨hdrb, pb, hneb, hevb, htagb, hcbH, _⟩
        have hbeq : (RoLitVal.strVal sa == RoLitVal.natVal nb) = false := by simp [BEq.beq]
        rw [hbeq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps
      | strVal sb =>
        rcases hb with ⟨hdrb, pb, hneb, hevb, htagb, hcbH, hcb0, hsb⟩
        have hbeq : (RoLitVal.strVal sa == RoLitVal.strVal sb) = (sa == sb) :=
          Bool.eq_iff_iff.mpr (by simp)
        rw [hbeq] at hQ
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hm ?_; rw [htaga]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hm ?_; rw [htagb]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hca0) hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcb0) hm ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_string_eq hStrEq hsa hsb hm ?_
          fsteps

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
