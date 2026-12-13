/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Spec
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.PropSls.Proofs1`: WP Proofs for `PropSls.Host` Helpers, Validator & `BVM1` Loader

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`) for:
`ev_rd32`, `ev_mask64`, `ev_rotl64`, `ev_rotr64`, `ev_ashr64`, `ev_rev64`, `ev_clz64`,
`ev_cpop64`, `ev_validate_node`, `ev_validate_bvp1`, `ev_load_bvm1`, `ev_bv_bin`, `ev_bv_un`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

/-! ## 1. Internal Specs for `PropSls.Host` Helpers -/

@[expose] public def evMask64Spec : Spec [i32] [i64] :=
  fun ⟨w, ⟨⟩⟩ mem Q _ => Q (mask64 w.toNat, ()) mem

@[expose] public def evRotl64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotl64 x w.toNat n.toNat, ()) mem

@[expose] public def evRotr64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotr64 x w.toNat n.toNat, ()) mem

@[expose] public def evAshr64Spec : Spec [i64, i32, i64] [i64] :=
  fun ⟨x, w, s, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evAshr64 x w.toNat s.toNat, ()) mem

@[expose] public def evRev64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRev64 x w.toNat, ()) mem

@[expose] public def evClz64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evClz64 x w.toNat, ()) mem

@[expose] public def evCpop64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evCpop64 x w.toNat, ()) mem

@[expose] public def evValidateBvp1Spec : Spec [i64, i64] [Ty.bool] :=
  fun ⟨progPtr, progLen, ⟨⟩⟩ mem Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes progPtr bs ⋆ R) mem ∧
      progLen.toNat = bs.length ∧
      bs.length < 2 ^ 40 ∧
      ∀ b : Bool, (b = true → ValidBvp1W64 bs) → Q (b, ()) mem

@[expose] public def evLoadBvm1Spec : Spec [i64, i32, i64, i64, i64] [Ty.bool] :=
  fun ⟨progPtr, nVars, modelPtr, modelLen, varValsPtr, ⟨⟩⟩ mem Q _ =>
    ∃ (progBs modelBs : List UInt8) (vs0 : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) varValsPtr vs0 ⋆ R) mem ∧
      ValidBvp1W64 progBs ∧
      nVars.toNat = u32At progBs 2 ∧
      modelLen.toNat = modelBs.length ∧
      modelBs.length < 2 ^ 40 ∧
      progBs.length < 2 ^ 40 ∧
      vs0.length = nVars.toNat ∧
      ∀ (ok : Bool) (vs' : List (BitVec 64)) (mem' : Mem 64),
        vs'.length = vs0.length →
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆
          array (t := i64) varValsPtr vs' ⋆ R) mem' →
        (ok = true → VarValsConsistent progBs vs') →
        Q (ok, ()) mem'

@[expose] public def evBvBinSpec : Spec [i32, i32, i64, i64] [i64] :=
  fun ⟨op, w, va, vb, ⟨⟩⟩ mem Q _ =>
    w.toNat ≤ 64 ∧ opAnd ≤ op.toNat ∧ op.toNat ≤ opUmod ∧
    (op.toNat = opAnd → Q ((va &&& vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opOr → Q ((va ||| vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opXor → Q ((va ^^^ vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opAdd → Q ((va + vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opMul → Q ((va * vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opUdiv →
      let m := mask64 w.toNat
      let a := va &&& m; let b := vb &&& m
      Q (if b == 0#64 then 0#64 else a / b, ()) mem) ∧
    (op.toNat = opUmod →
      let m := mask64 w.toNat
      let a := va &&& m; let b := vb &&& m
      Q (if b == 0#64 then a else a % b, ()) mem)

@[expose] public def evBvUnSpec : Spec [i32, i32, i64, i32] [i64] :=
  fun ⟨op, w, va, arg, ⟨⟩⟩ mem Q _ =>
    w.toNat ≤ 64 ∧ opNot ≤ op.toNat ∧ op.toNat ≤ opCpop ∧
    (op.toNat = opNot → Q (~~~va &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opRotL → Q (evRotl64 va w.toNat arg.toNat, ()) mem) ∧
    (op.toNat = opRotR → Q (evRotr64 va w.toNat arg.toNat, ()) mem) ∧
    (op.toNat = opAshrC → Q (evAshr64 va w.toNat arg.toNat, ()) mem) ∧
    (op.toNat = opReverse → Q (evRev64 va w.toNat, ()) mem) ∧
    (op.toNat = opClz → Q (evClz64 va w.toNat, ()) mem) ∧
    (op.toNat = opCpop → Q (evCpop64 va w.toNat, ()) mem)

/-! ## 2. Pure Arithmetic & Byte Helpers -/

public theorem bv32_u32At_toNat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 32 (u32At bs idx)).toNat = u32At bs idx := by
  have hlt : u32At bs idx < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs idx
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem rot_rem_zero {n w : BitVec 32} (h : n % w = 0#32) :
    n.toNat % w.toNat = 0 := by
  simpa [BitVec.toNat_umod] using congrArg BitVec.toNat h

private theorem rot_rem_shifts {n w : BitVec 32} (hwne : w.toNat ≠ 0) (hw64 : w.toNat ≤ 64)
    (hne : n % w ≠ 0#32) :
    n.toNat % w.toNat ≠ 0 ∧
    (BitVec.setWidth 64 (n % w)).toNat % 64 = n.toNat % w.toNat ∧
    (BitVec.setWidth 64 (w - n % w)).toNat % 64 = w.toNat - n.toNat % w.toNat := by
  have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
  have hrne : n.toNat % w.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (hmod.trans hz))
  have hlt : n.toNat % w.toNat < w.toNat := Nat.mod_lt _ (Nat.pos_of_ne_zero hwne)
  refine ⟨hrne, ?_, ?_⟩
  · rw [BitVec.toNat_setWidth, hmod]; omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hmod]; omega

private theorem pred32_mod64 {b : Nat} (h0 : 0 < b) (h64 : b ≤ 64) :
    (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + b) % 2 ^ 32 % 2 ^ 64 % 64 = b - 1 := by
  change (2 ^ 32 - 1 + b) % 2 ^ 32 % 2 ^ 64 % 64 = b - 1; omega

private theorem evRev64Aux_step (v : BitVec 64) {w i : Nat} (r : BitVec 64) (hlt : i < w) :
    evRev64Aux v w (w - i) r =
      evRev64Aux v w (w - (i + 1))
        (if (v >>> i &&& 1#64) != 0#64 then r ||| (1#64 <<< (w - 1 - i)) else r) := by
  rw [show w - i = (w - (i + 1)) + 1 by omega, evRev64Aux]
  simp [show w - ((w - (i + 1)) + 1) = i by omega]

private theorem evClz64Aux_step (v : BitVec 64) {b : Nat} (c : Nat) (hpos : 0 < b) :
    evClz64Aux v b c =
      if (v >>> (b - 1) &&& 1#64) != 0#64 then c else evClz64Aux v (b - 1) (c + 1) := by
  conv => lhs; rw [show b = (b - 1) + 1 by omega, evClz64Aux]

private theorem bit64_and1_toNat (v : BitVec 64) (i : Nat) :
    (v >>> i &&& 1#64).toNat = if (v >>> i &&& 1#64) != 0#64 then 1 else 0 := by
  have hle1 : (v >>> i &&& 1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  cases hne : ((v >>> i &&& 1#64) != 0#64)
  · simp [bne_eq_false_iff_eq.mp hne]
  · have hne0 : (v >>> i &&& 1#64).toNat ≠ 0 :=
      fun h => (bne_iff_ne.mp hne) (BitVec.eq_of_toNat_eq h)
    simp only [↓reduceIte]; omega

/-! ## 3. WP Proofs for `ev_rd32`, `ev_mask64`, `ev_rotl64` .. `ev_cpop64` -/

public theorem ev_rd32_wp (Γ : Env) :
    ∀ xs m Q X, evRd32Spec xs m Q X → Func.wp Γ ev_rd32_body xs m Q X := by
  rintro ⟨ptr, idx, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hfit, hlen, hQ⟩
  unfold Func.wp ev_rd32_body
  have hsh : (idx <<< (2 : Nat)).toNat = 4 * idx.toNat := by wnf_omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ld0 ld1 ld2 ld3
      have hk0 : (idx <<< (2 : Nat)).toNat < bs.length := by omega
      have hk1 : (idx <<< (2 : Nat)).toNat + 1 < bs.length := by omega
      have hk2 : (idx <<< (2 : Nat)).toNat + 2 < bs.length := by omega
      have hk3 : (idx <<< (2 : Nat)).toNat + 3 < bs.length := by omega
      rw [show ld0 = _ from ofInt8_ofBytes_take1 bs _ hk0,
        show ld1 = _ from ofInt8_ofBytes_take1 bs _ hk1,
        show ld2 = _ from ofInt8_ofBytes_take1 bs _ hk2,
        show ld3 = _ from ofInt8_ofBytes_take1 bs _ hk3]
      have hgetD : u32At bs idx.toNat =
          u32OfBytesLE (bs[(idx <<< (2 : Nat)).toNat]'hk0)
            (bs[(idx <<< (2 : Nat)).toNat + 1]'hk1)
            (bs[(idx <<< (2 : Nat)).toNat + 2]'hk2)
            (bs[(idx <<< (2 : Nat)).toNat + 3]'hk3) := by
        unfold u32At
        simp [List.getD_eq_getElem?_getD, hsh,
          show 4 * idx.toNat < bs.length by omega,
          show 4 * idx.toNat + 1 < bs.length by omega,
          show 4 * idx.toNat + 2 < bs.length by omega,
          show 4 * idx.toNat + 3 < bs.length by omega]
      rw [hgetD] at hQ
      change Q ((BitVec.ofNat 8 _).setWidth 32 |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (8 : Nat)) |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (16 : Nat)) |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (24 : Nat)), ()) mem
      rwa [u32OfBytesLE_pack]

public theorem ev_mask64_wp (Γ : Env) :
    ∀ xs m Q X, evMask64Spec xs m Q X → Func.wp Γ ev_mask64_body xs m Q X := by
  rintro ⟨w, ⟨⟩⟩ mem Q X hQ
  dsimp (config := { zeta := false }) only [evMask64Spec] at hQ
  unfold Func.wp ev_mask64_body
  sym =>
    fsteps
    · tactic => simpa [mask64, show w.toNat = 0 by wnf_omega] using hQ
    · tactic =>
        have hw64 : 64 ≤ w.toNat := by wnf_omega
        simpa [mask64, show w.toNat ≠ 0 by omega, hw64] using hQ
    · tactic =>
        have hne : w.toNat ≠ 0 := by wnf_omega
        have hlt : ¬ (64 ≤ w.toNat) := by wnf_omega
        simpa [mask64, hne, hlt, Nat.mod_eq_of_lt (by omega : w.toNat < 64)] using hQ

public theorem ev_rotl64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evRotl64Spec xs m Q X → Func.wp Γ ev_rotl64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_rotl64_body
  sym =>
    fsteps
    · tactic => simpa [evRotl64, show w.toNat = 0 by wnf_omega] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by wnf_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp (config := { zeta := false }) only [evMask64Spec]
        sym =>
          fsteps
          · tactic => simpa [evRotl64, hwne, rot_rem_zero ‹_›] using hQ
          · tactic =>
              obtain ⟨hrne, ha, hb⟩ := rot_rem_shifts hwne hw64 ‹_›
              rw [ha, hb]; simpa [evRotl64, hwne, hrne] using hQ

public theorem ev_rotr64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evRotr64Spec xs m Q X → Func.wp Γ ev_rotr64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_rotr64_body
  sym =>
    fsteps
    · tactic => simpa [evRotr64, show w.toNat = 0 by wnf_omega] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by wnf_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp (config := { zeta := false }) only [evMask64Spec]
        sym =>
          fsteps
          · tactic => simpa [evRotr64, hwne, rot_rem_zero ‹_›] using hQ
          · tactic =>
              obtain ⟨hrne, ha, hb⟩ := rot_rem_shifts hwne hw64 ‹_›
              rw [ha, hb]; simpa [evRotr64, hwne, hrne] using hQ

public theorem ev_ashr64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evAshr64Spec xs m Q X → Func.wp Γ ev_ashr64_body xs m Q X := by
  rintro ⟨x, w, s, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_ashr64_body
  sym =>
    fsteps
    · tactic => simpa [evAshr64, show w.toNat = 0 by wnf_omega] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by wnf_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp (config := { zeta := false }) only [evMask64Spec]
        have hwm1 := pred32_mod64 (Nat.pos_of_ne_zero hwne) hw64
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hge : w.toNat ≤ s.toNat := by wnf_omega
              sym =>
                fsteps
                · tactic =>
                    rename_i hc; rw [hwm1] at hc
                    simpa [evAshr64, hwne, hge,
                      show (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 from hc]
                      using hQ
                · tactic =>
                    rename_i hc; rw [hwm1] at hc
                    simpa [evAshr64, hwne, hge,
                      show (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 = 0#64 from hc]
                      using hQ
          · ftactic =>
              have hlt : ¬ (w.toNat ≤ s.toNat) := by wnf_omega
              have hs64 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
              refine wp_join_state (ts := [i64]) (fun res' : BitVec 64 => (res', ()))
                (fun res' mJ => mJ = mem ∧ res' = evAshr64 x w.toNat s.toNat) ?_ ?_
              · intro _J res' mJ ⟨hmem, hres⟩
                subst hmem; subst hres; sym => fsteps
              · intro J hJ
                sym =>
                  fsteps
                  · tactic =>
                      rename_i hc2
                      rw [hwm1] at hc2
                      have hc2' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 := hc2
                      have hspos : 0 < s.toNat := by wnf_omega
                      have hsub64 : (BitVec.setWidth 64 w - s).toNat % 64 = w.toNat - s.toNat := by
                        wnf_omega
                      rw [hs64, hsub64]
                      exact ⟨rfl, by simp [evAshr64, hwne, hlt, hspos, hc2']⟩
                  · tactic =>
                      rw [hs64]
                      exact ⟨rfl, by simp [evAshr64, hwne, show s.toNat = 0 by wnf_omega]⟩
                  · tactic =>
                      rename_i hc
                      rw [hwm1] at hc; rw [hs64]
                      have hc' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 = 0#64 := hc
                      exact ⟨rfl, by simp [evAshr64, hwne, hlt, hc']⟩

public theorem ev_rev64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evRev64Spec xs m Q X → Func.wp Γ ev_rev64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_rev64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp (config := { zeta := false }) only [evMask64Spec]
      let v := x &&& mask64 w.toNat
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64, i32])
            (fun (r, i, ()) ml =>
              ml = mem ∧ i.toNat ≤ w.toNat ∧
              evRev64Aux v w.toNat (w.toNat - i.toNat) r = evRev64 x w.toNat)
            (fun (_, i, ()) _ => w.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (r, i, ()) ml hi ih => ?_)
          · sym =>
              fsteps
              tactic => exact ⟨rfl, Nat.zero_le _, by simp [evRev64, v]⟩
          · rcases hi with ⟨rfl, hle, heq⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hilt : i.toNat < w.toNat := by wnf_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                  refine wp_join_state (ts := [i64]) (fun r' : BitVec 64 => (r', ()))
                    (fun r' mJ => mJ = ml ∧
                      evRev64Aux v w.toNat (w.toNat - (i.toNat + 1)) r' = evRev64 x w.toNat) ?_ ?_
                  · intro _J r' mJ ⟨rfl, hreq⟩
                    sym =>
                      fsteps
                      · tactic => rw [hi1]; omega
                      · tactic => exact ⟨rfl, by rw [hi1]; omega, by rw [hi1]; exact hreq⟩
                  · intro J hJ
                    have hi64 : i.toNat % 2 ^ 64 % 64 = i.toNat := by omega
                    rw [evRev64Aux_step v r hilt] at heq
                    sym =>
                      fsteps
                      · tactic =>
                          rename_i hc; rw [hi64] at hc
                          have hc' : (x &&& mask64 w.toNat) >>> i.toNat &&& 1#64 ≠ 0#64 := hc
                          have h1sub : (BitVec.setWidth 64 (w - 1 - i)).toNat % 64 =
                              w.toNat - 1 - i.toNat := by wnf_omega
                          rw [h1sub]; exact ⟨rfl, by simpa [v, hc'] using heq⟩
                      · tactic =>
                          rename_i hc; rw [hi64] at hc
                          have hc' : (x &&& mask64 w.toNat) >>> i.toNat &&& 1#64 = 0#64 := hc
                          exact ⟨rfl, by simpa [v, hc'] using heq⟩
              · ftactic =>
                  rw [show i.toNat = w.toNat by wnf_omega, Nat.sub_self] at heq
                  simp only [evRev64Aux] at heq; rwa [heq]

public theorem ev_clz64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evClz64Spec xs m Q X → Func.wp Γ ev_clz64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_clz64_body
  sym =>
    fsteps_nogrp
    · ftactic => simpa [evClz64, show w.toNat = 0 by wnf_omega] using hQ
    · ftactic =>
        have hwne : w.toNat ≠ 0 := by wnf_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp (config := { zeta := false }) only [evMask64Spec]
        let v := x &&& mask64 w.toNat
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i32])
              (fun (c, bit, ()) ml =>
                ml = mem ∧ bit.toNat ≤ w.toNat ∧ c.toNat + bit.toNat = w.toNat ∧
                evClz64Aux v bit.toNat c.toNat = evClz64Aux v w.toNat 0)
              (fun (_, bit, ()) _ => bit.toNat)
              (fun J hJ => ?_) (fun J (c, bit, ()) ml hi ih => ?_)
            · sym =>
                fsteps
                tactic => exact ⟨rfl, Nat.le_refl _, by simp, rfl⟩
            · rcases hi with ⟨rfl, hle, hsum, heq⟩
              sym =>
                fsteps
                · tactic =>
                    rename_i hc
                    have hpos : 0 < bit.toNat := by wnf_omega
                    rw [pred32_mod64 hpos (Nat.le_trans hle hw64)] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (bit.toNat - 1) &&& 1#64 ≠ 0#64 := hc
                    rw [evClz64Aux_step v c.toNat hpos] at heq
                    simp only [v, bne_iff_ne, ne_eq, hc', not_false_eq_true, ↓reduceIte] at heq
                    have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = c := by
                      rw [← heq]; exact BitVec.eq_of_toNat_eq (by simp)
                    simpa [evClz64, hwne, v, hc_eq] using hQ
                · tactic => wnf_omega
                · tactic =>
                    rename_i hc
                    have hpos : 0 < bit.toNat := by wnf_omega
                    have hbm1 : (bit - 1).toNat = bit.toNat - 1 := by wnf_omega
                    have hc1 : (c + 1).toNat = c.toNat + 1 := by wnf_omega
                    rw [pred32_mod64 hpos (Nat.le_trans hle hw64)] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (bit.toNat - 1) &&& 1#64 = 0#64 := hc
                    rw [evClz64Aux_step v c.toNat hpos] at heq
                    simp only [v, bne_iff_ne, ne_eq, hc', not_true_eq_false, ↓reduceIte] at heq
                    refine ⟨rfl, by rw [hbm1]; omega, by rw [hbm1, hc1]; omega, ?_⟩
                    rwa [hbm1, hc1]
                · tactic =>
                    rw [show bit.toNat = 0 by wnf_omega, evClz64Aux] at heq
                    have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = c := by
                      rw [← heq]; exact BitVec.eq_of_toNat_eq (by simp)
                    simpa [evClz64, hwne, v, hc_eq] using hQ

public theorem ev_cpop64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evCpop64Spec xs m Q X → Func.wp Γ ev_cpop64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_cpop64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp (config := { zeta := false }) only [evMask64Spec]
      let v := x &&& mask64 w.toNat
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64, i32])
            (fun (c, i, ()) ml =>
              ml = mem ∧ i.toNat ≤ w.toNat ∧ c.toNat ≤ i.toNat ∧
              c.toNat = evCpop64Aux v i.toNat 0)
            (fun (_, i, ()) _ => w.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (c, i, ()) ml hi ih => ?_)
          · sym =>
              fsteps
              tactic => exact ⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩
          · rcases hi with ⟨rfl, hle, hcle, hceq⟩
            sym =>
              fsteps
              · tactic => wnf_omega
              · tactic =>
                  have hilt : i.toNat < w.toNat := by wnf_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                  have hi64 : (BitVec.setWidth 64 i).toNat % 64 = i.toNat := by wnf_omega
                  have hc1' : (c + ((x &&& mask64 w.toNat) >>>
                      ((BitVec.setWidth 64 i).toNat % 64) &&& 1)).toNat =
                      c.toNat + (if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0) := by
                    rw [hi64]; change (c + (v >>> i.toNat &&& 1#64)).toNat = _
                    rw [BitVec.toNat_add, bit64_and1_toNat]
                    split <;> exact Nat.mod_eq_of_lt (by omega)
                  refine ⟨rfl, by rw [hi1]; omega, by rw [hc1', hi1]; split <;> omega, ?_⟩
                  rw [hc1', hi1, evCpop64Aux, Nat.zero_add]
                  have hadd := evCpop64Aux_add v i.toNat 0
                    (if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0)
                  rw [Nat.zero_add] at hadd
                  rw [hadd, hceq]
              · tactic =>
                  rw [show i.toNat = w.toNat by wnf_omega] at hceq
                  have hc_eq : BitVec.ofNat 64 (evCpop64Aux v w.toNat 0) = c := by
                    rw [← hceq]; exact BitVec.eq_of_toNat_eq (by simp)
                  simpa [evCpop64, v, hc_eq] using hQ

/-! ## 4. WP Proofs for `ev_bv_bin`, `ev_bv_un` -/

public theorem ev_bv_bin_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evBvBinSpec xs m Q X → Func.wp Γ ev_bv_bin_body xs m Q X := by
  rintro ⟨op, w, va, vb, ⟨⟩⟩ mem Q X ⟨_hw, hopLo, hopHi, hAnd, hOr, hXor, hAdd, hMul, hUdiv, hUmod⟩
  dsimp only [opAnd, opOr, opXor, opAdd, opMul, opUdiv, opUmod] at *
  unfold Func.wp ev_bv_bin_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp (config := { zeta := false }) only [evMask64Spec]
      sym =>
        fsteps
        · tactic => exact hAnd (by wnf_omega)
        · tactic => exact hOr (by wnf_omega)
        · tactic => exact hXor (by wnf_omega)
        · tactic => exact hAdd (by wnf_omega)
        · tactic => exact hMul (by wnf_omega)
        · tactic =>
            simpa [show (vb &&& mask64 w.toNat) = 0#64 from ‹_›] using hUdiv (by wnf_omega)
        · tactic =>
            simpa [show (vb &&& mask64 w.toNat) ≠ 0#64 from ‹_›] using hUdiv (by wnf_omega)
        · tactic =>
            simpa [show (vb &&& mask64 w.toNat) = 0#64 from ‹_›] using hUmod (by wnf_omega)
        · tactic =>
            simpa [show (vb &&& mask64 w.toNat) ≠ 0#64 from ‹_›] using hUmod (by wnf_omega)

public theorem ev_bv_un_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec)
    (hRotl : Γ.Has "ev_rotl64" evRotl64Spec)
    (hRotr : Γ.Has "ev_rotr64" evRotr64Spec)
    (hAshr : Γ.Has "ev_ashr64" evAshr64Spec)
    (hRev : Γ.Has "ev_rev64" evRev64Spec)
    (hClz : Γ.Has "ev_clz64" evClz64Spec)
    (hCpop : Γ.Has "ev_cpop64" evCpop64Spec) :
    ∀ xs m Q X, evBvUnSpec xs m Q X → Func.wp Γ ev_bv_un_body xs m Q X := by
  rintro ⟨op, w, va, arg, ⟨⟩⟩ mem Q X
    ⟨hw, hopLo, hopHi, hNot, hRotL, hRotR, hAshrC, hRev_, hClz_, hCpop_⟩
  dsimp only [opNot, opRotL, opRotR, opAshrC, opReverse, opClz, opCpop] at *
  unfold Func.wp ev_bv_un_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp (config := { zeta := false }) only [evMask64Spec]
      sym =>
        fsteps
        · tactic => exact hNot (by wnf_omega)
        · tactic => exact wp_call_of_spec _ _ (hRotl _ mem _ X ⟨hw, hRotL (by wnf_omega)⟩)
        · tactic => exact wp_call_of_spec _ _ (hRotr _ mem _ X ⟨hw, hRotR (by wnf_omega)⟩)
        · tactic =>
            refine wp_call_of_spec _ _ (hAshr (va, w, arg.setWidth 64, ()) mem _ X ⟨hw, ?_⟩)
            dsimp only [evAshr64Spec]
            rw [BvBits.bv_toNat_setWidth_of_le arg (by decide)]
            exact hAshrC (by wnf_omega)
        · tactic => exact wp_call_of_spec _ _ (hRev _ mem _ X ⟨hw, hRev_ (by wnf_omega)⟩)
        · tactic => exact wp_call_of_spec _ _ (hClz _ mem _ X ⟨hw, hClz_ (by wnf_omega)⟩)
        · tactic => exact wp_call_of_spec _ _ (hCpop _ mem _ X ⟨hw, hCpop_ (by wnf_omega)⟩)

end LeanQbe.T.Examples.Bitblast.PropSls
