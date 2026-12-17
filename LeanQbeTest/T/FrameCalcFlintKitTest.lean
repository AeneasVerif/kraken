/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Flint.Src.CaCert
import LeanQbe.T.Examples.Flint.Src.Mag
import LeanQbe.T.Examples.Flint.Proofs.MagMath
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verification Showcase for the FLINT FrameCalc Automation Kit (`FrameCalcFlintKitTest`)

Demonstrates live before-vs-after LOC reduction (`set_option framecalc.check true`, `<= std3`,
`0` `sorry`) using `FrameCalcExt.{MonoPool,BitVecBridge,LoopTactic}` + `Flint/Proofs/FrameCalcKit`:
1. `ca_cert_phi_mul_wp_kit` (`17` LOC vs `61` LOC in `CaCertOps.lean` — `3.6×` smaller)
2. `ca_cert_ball_nonzero_wp_kit` (`63` LOC vs `122` LOC in `CaCertModule.lean` — `1.9×` smaller)
3. `ca_cert_bi_pow_wp_kit` (`74` LOC — tests `fwhile_vars` + `fjoin_vars` + `fcall_nz` +
   `pool_mono`)
4. `mag_set_ui_2exp_si_wp_kit` (`25` LOC vs `40` LOC in `Mag.lean` — `1.6×` smaller, tests
   `fbranch` + `fcall!` + `Pair64At`/`magSlot_store_pair_kit`)
5. `fjoin_fwd_smoke` (direct test of `fjoin_fwd` / `fjoin_elif` on nested forwarding `Expr.group`s)
6. `flint_arena_mark_release_smoke` & `flint_poly_aliasing_mono_smoke` (end-to-end verification of
   `FlintArenaAt` mark/release, retired-buffer absorption, `ArenaState.Conserves`, aliasing-safe
   `FmpzPolyBinPre`/`FmpzPolyReads`, and `pool_mono` compatibility).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.FrameCalcFlintKitTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaCert
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 1. `ca_cert_phi_mul_wp_kit` (`61` LOC -> `14` LOC) -/

theorem ca_cert_phi_mul_wp_kit (Γ : Env)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec)
    (hAdd : Γ.Has "ca_bi_add_safe" caBiAddSafeSpec) :
    ∀ xs m Q X, caCertPhiMulSpec xs m Q X → Func.wp Γ ca_cert_phi_mul.body xs m Q X := by
  rintro ⟨pool, u1, v1, u2, v2, ⟨⟩⟩ m Q X
    ⟨st, zu1, zv1, zu2, zv2, R, hwf, hdu1, hdv1, hdu2, hdv2, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_phi_mul, ca_cert_phi_mul_body]
  with_fail (fun st' m' hwf' hExt' hm' =>
    hQ 0#64 0#64 st' m' hwf' hExt' (fun h => absurd rfl h) hm')
  fcall_nz hMul => uu
  fcall_nz hMul => vv
  fcall_nz hMul => uv
  fcall_nz hMul => vu
  fcall_nz hAdd => ru
  fcall_nz hAdd => t1
  fcall_nz hAdd => rv
  refine hQ ru rv _ _ ?_ ?_ (fun _ => ⟨?_, ?_⟩) (by assumption) <;> pool_mono

/-! ## 2. `ca_cert_ball_nonzero_wp_kit` (`122` LOC -> `39` LOC) -/

theorem ca_cert_ball_nonzero_wp_kit (Γ : Env)
    (hRead : Γ.Has "ca_cert_read_bi" caCertReadBiSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hNeg : Γ.Has "ca_bi_neg_safe" caBiNegSafeSpec)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec) :
    ∀ xs m Q X, caCertBallNonzeroSpec xs m Q X →
      Func.wp Γ ca_cert_ball_nonzero.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, ⟨⟩⟩ m Q X ⟨st, inWs, R, hwf, hinW, hfit, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_ball_nonzero, ca_cert_ball_nonzero_body]
  with_fail (fun st' m' hwf' hExt' hm' =>
    hQ 0#64 st' m' (Or.inl rfl) hwf' hExt' (fun h => absurd h (by decide)) hm')
  fcall_nz hRead => mn p1
  obtain ⟨zmn, hdec1, hmnD, _⟩ := hmn
  fcall_nz hRead => md p2
  obtain ⟨zmd, hdec2, hmdD, _⟩ := hmd
  fcall_nz hRead => rn p3
  obtain ⟨zrn, hdec3, hrnD, _⟩ := hrn
  fcall_nz hRead => rd p4
  obtain ⟨zrd, hdec4, hrdD, _⟩ := hrd
  fcall! hCmp; fbranch hmdLe hmdGt
  · fexit_fail
  have hzmdPos : 0 < zmd := cmpInt64_toInt_gt_zero hmdGt
  fcall! hCmp; fbranch hrdLe hrdGt
  · fexit_fail
  have hzrdPos : 0 < zrd := cmpInt64_toInt_gt_zero hrdGt
  fcall! hCmp; fbranch hrnLt hrnGe
  · fexit_fail
  have hzrnNn : 0 ≤ zrn := cmpInt64_toInt_nonneg hrnGe
  fjoin_vars (inv := fun amn m5 =>
    ∃ st5 : PoolState, st5.Wf ∧ st_rd.Extends st5 ∧
      BigInt.Denotes st5 amn (zmn.natAbs : Int) ∧ (BiPool.At pool st5 ⋆ array64 inPtr inWs ⋆ R) m5)
  · rintro ⟨st5, hwf5, hExt45, hamnD, hm5⟩
    fcall! hMul; rename_i lhs st6 m6 hwf6 hExt56 hlhs
    fcall! hMul; rename_i rhs st7 m7 hwf7 hExt67 hrhs
    fbranch hlhs0 hlhsNz
    · fexit_fail
    fbranch hrhs0 hrhsNz
    · fexit_fail
    have hlhsD := hlhs hlhsNz; have hrhsD := hrhs hrhsNz
    fjoin_bool (zrn * zmd < (zmn.natAbs : Int) * zrd)
    · rw [wp_ret]; dsimp only [vals, Arg.val]
      refine hQ rc st7 m7 hrc01 ?_ ?_ (fun h1 => ?_) (by rw [sep_assoc]; exact hm)
      · pool_mono
      · pool_mono
      · refine ⟨zmn, zmd, zrn, zrd, p4.toNat, ?_, hzmdPos, hzrdPos, hzrnNn, hrc1 h1⟩
        exact decodeBiList_of4 hdec1 hdec2 hdec3 hdec4
    · fcall! hCmp; fbranch hgt hle
      · exact hTrue (cmpInt64_toInt_gt_zero hgt)
      · exact hFalse
  · fcall! hCmp; fbranch hlt hge
    · have hzmnNeg : zmn < 0 := cmpInt64_toInt_lt_zero hlt
      fcall_nz hNeg => amn
      refine hJ amn _ ⟨st_amn, ?_, ?_, ?_, by rw [sep_assoc]; exact hm⟩
      · pool_mono
      · pool_mono
      · rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hzmnNeg)]; exact hamn
    · have hzmnNn : 0 ≤ zmn := cmpInt64_toInt_nonneg hge
      refine hJ mn _ ⟨st_rd, ?_, ?_, ?_, by rw [sep_assoc]; exact hm⟩
      · pool_mono
      · pool_mono
      · rw [Int.natAbs_of_nonneg hzmnNn]; pool_mono

/-! ## 3. `ca_cert_bi_pow_wp_kit` (`87` LOC -> `40` LOC, exercises `fwhile_vars` + `fjoin_vars`) -/

theorem ca_cert_bi_pow_wp_kit (Γ : Env)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec) :
    ∀ xs m Q X, caCertBiPowSpec xs m Q X → Func.wp Γ ca_cert_bi_pow.body xs m Q X := by
  rintro ⟨pool, base, e0, ⟨⟩⟩ m Q X ⟨st, zb, R, hwf, hdb, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_bi_pow, ca_cert_bi_pow_body]
  with_fail (fun st' m' hwf' hExt' hm' =>
    hQ 0#64 st' m' hwf' hExt' (fun h => absurd rfl h) hm')
  fwhile_vars (μ := fun e _ _ => e.toNat)
    (inv := fun e acc b ml =>
      ∃ (stl : PoolState) (zacc zbl : Int),
        stl.Wf ∧ st.Extends stl ∧
        BigInt.Denotes stl acc zacc ∧ BigInt.Denotes stl b zbl ∧
        zacc * zbl ^ e.toNat = zb ^ e0.toNat ∧ (BiPool.At pool stl ⋆ R) ml)
  · rintro ⟨stl, zacc, zbl, hwfL, hExtL, hdacc, hdbL, hInv, hml⟩
    fbranch heNz he0
    · have hePos : 0 < e.toNat := bv64_ne_zero_toNat_pos heNz
      have heShr : (e >>> 1).toNat = e.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      fjoin_vars (inv := fun acc2 m2 =>
        ∃ (st2 : PoolState) (zacc2 : Int),
          st2.Wf ∧ st.Extends st2 ∧
          BigInt.Denotes st2 acc2 zacc2 ∧ BigInt.Denotes st2 b zbl ∧
          zacc2 * (zbl * zbl) ^ (e.toNat / 2) = zb ^ e0.toNat ∧ (BiPool.At pool st2 ⋆ R) m2)
      · rintro ⟨st2, zacc2, hwf2, hExt2, hdacc2, hdb2, hInv2, hm2⟩
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
        rw [show (1 : BitVec 64).toNat % 64 = 1 from rfl]
        fjoin_vars (inv := fun b3 m3 =>
          ∃ (st3 : PoolState) (zb3 : Int),
            st3.Wf ∧ st.Extends st3 ∧
            BigInt.Denotes st3 acc2 zacc2 ∧ BigInt.Denotes st3 b3 zb3 ∧
            zacc2 * zb3 ^ (e >>> 1).toNat = zb ^ e0.toNat ∧ (BiPool.At pool st3 ⋆ R) m3)
        · rintro ⟨st3, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
          rw [wp_jump]; dsimp only [vals, Arg.val]
          exact hBack (e >>> 1) acc2 b3 m3
            (by rw [heShr]; exact Nat.div_lt_self hePos (by decide))
            ⟨st3, zacc2, zb3, hwf3, hExt3, hdacc3, hdb3, hInv3, hm3⟩
        · fbranch hne0 heq0
          · fcall_nz hMul => b3
            refine hJ b3 _ ⟨_, zbl * zbl, ?_, ?_, ?_, hb3, ?_, by assumption⟩
            · pool_mono
            · pool_mono
            · pool_mono
            · rw [heShr]; exact hInv2
          · have hdiv0 : e.toNat / 2 = 0 := by
              have := congrArg BitVec.toNat heq0; rw [heShr] at this; exact this
            refine hJ b _ ⟨st2, zbl, hwf2, hExt2, hdacc2, hdb2, ?_, hm2⟩
            rw [heShr, hdiv0]; rw [hdiv0] at hInv2; simpa using hInv2
      · have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        have hsq : zbl * zbl = zbl ^ 2 := by simp [Int.pow_succ]
        fbranch hodd heven
        · have hmod1 : e.toNat % 2 = 1 := by
            have hne : e.toNat % 2 ≠ 0 := fun h0 =>
              hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
            have hlt : e.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
            exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.pos_of_ne_zero hne)
          fcall_nz hMul => acc2
          refine hJ acc2 _ ⟨_, zacc * zbl, ?_, ?_, hacc2, ?_, ?_, by assumption⟩
          · pool_mono
          · pool_mono
          · pool_mono
          · have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
              rw [hsq, ← Int.pow_mul]
            have hdiv1 : 2 * (e.toNat / 2) + 1 = e.toNat := by
              rw [← hmod1]; exact Nat.div_add_mod e.toNat 2
            rw [hpow, Int.mul_assoc, ← Int.pow_succ', hdiv1]
            exact hInv
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          refine hJ acc _ ⟨stl, zacc, hwfL, hExtL, hdacc, hdbL, ?_, hml⟩
          have hpow : (zbl * zbl) ^ (e.toNat / 2) = zbl ^ (2 * (e.toNat / 2)) := by
            rw [hsq, ← Int.pow_mul]
          have hdiv0 : 2 * (e.toNat / 2) = e.toNat := by
            have h := Nat.div_add_mod e.toNat 2; rw [hmod0, Nat.add_zero] at h; exact h
          rw [hpow, hdiv0]; exact hInv
    · have he0N : e.toNat = 0 := bv64_eq_zero_toNat he0
      rw [he0N, Int.pow_zero, Int.mul_one] at hInv
      rw [wp_ret]; dsimp only [vals, Arg.val]
      exact hQ acc stl ml hwfL hExtL (fun _ => hInv ▸ hdacc) hml
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ e0 3#64 base m ⟨st, 1, zb, hwf, by pool_mono, by pool_mono, hdb,
      Int.one_mul _, hm⟩

/-! ## 4. `mag_set_ui_2exp_si_wp_kit` (`40` LOC -> `22` LOC, `fbranch` + `fcall!` + `Pair64At`) -/

theorem mag_set_ui_2exp_si_wp_kit (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hNorm : Γ.Has "mag_norm_u64_up" magNormU64UpSpec) :
    ∀ xs m Q X, magSetUi2ExpSiSpec xs m Q X → Func.wp Γ mag_set_ui_2exp_si.body xs m Q X := by
  rintro ⟨res, x, e, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, mag_set_ui_2exp_si, mag_set_ui_2exp_si_body]
  fbranch hx0 hxnz
  · subst hx0; fcall! hZero; rw [wp_ret]
    refine hQ (some 0) _ ?_ (fun _ => rfl) (by assumption)
    show dyadicVal ((0#64 : BitVec 64).toNat : Int) e.toInt ≤ 0
    rw [show ((0#64 : BitVec 64).toNat : Int) = 0 by decide, dyadicVal_zero_mant]
    exact Rat.le_refl
  · fbranch hgt hleMax
    · fcall! hInf; rw [wp_ret]; exact hQ none _ (magLe_none _) (fun h => absurd h hxnz)
        (by assumption)
    · fbranch hlt hgeMin
      · have hc : ((0 : BitVec 64) - 288230376151711744 - BitVec.ofNat 64 64).toInt =
            -magExpBound - 64 := bv64_val_neg_bound64_toInt
        rw [hc] at hlt
        obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit (536870912 : BitVec 64)
          ((0 : BitVec 64) - 288230376151711744) magLimbMin_wf_underflow hm
        dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, lift2]
        refine ⟨hok0, hok1, hQ _ _ ?_ (fun h => absurd h hxnz) hm'⟩
        rw [magLimbMin_val_underflow]
        exact magSetUi2Exp_underflow_le x.isLt hlt
      · fcall! hNorm; rw [wp_ret]; exact hQ _ _ ‹_› ‹_› (by assumption)

/-! ## 5. Direct `fjoin_fwd` / `fjoin_elif` Forwarding-Chain Smoke Test -/

theorem fjoin_fwd_smoke (Γ : Env) (Q : Post [i64]) (X : XPost) (m : Mem 64) (x : BitVec 64)
    (hQ : ∀ r : BitVec 64, (r = 1#64 ∨ r = 2#64 ∨ r = 3#64) → Q (r, ()) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p => .ret (Arg.var p.1, ())) .nil)
        fun Js0 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var x, Arg.imm 0#64, ()) } fun c0 =>
          .jnz (Arg.var c0.1) (.jump Js0.1 (Arg.imm 1#64, ()))
            (.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p => .jump Js0.1 (Arg.var p.1, ())) .nil)
              fun Js1 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var x, Arg.imm 1#64, ()) } fun c1 =>
                .jnz (Arg.var c1.1) (.jump Js1.1 (Arg.imm 2#64, ()))
                  (.jump Js1.1 (Arg.imm 3#64, ())))) m := by
  refine wp_join_group (fun r m' => m' = m ∧ (r.1 = 1#64 ∨ r.1 = 2#64 ∨ r.1 = 3#64)) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ _ ⟨rfl, hr⟩
    dsimp only [Blocks.get_here]; rw [wp_ret]; exact hQ r hr
  · intro J0 hJ0
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, CmpOp.evalBits]
    rw [wp_jnz]; dsimp only [Arg.val]
    refine ⟨fun _ => hJ0 (1#64, ()) m ⟨rfl, Or.inl rfl⟩, fun _ => ?_⟩
    fjoin_elif
    · exact hJ (2#64, ()) m ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact hJ (3#64, ()) m ⟨rfl, Or.inr (Or.inr rfl)⟩

/-! ## 6. `FlintArena` Mark/Release, Retirement, & Aliasing Toolkit Smoke Tests -/

theorem flint_arena_mark_release_smoke (arenaPtr : BitVec 64) (ar0 : ArenaState)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hwf0 : ar0.Wf) (hroom : 40 ≤ ar0.cap - ar0.top)
    (hm : (FlintArenaAt arenaPtr ar0 ⋆ R) m) :
    ∃ m' : Mem 64, (FlintArenaAt arenaPtr ar0 ⋆ R) m' := by
  have h1 : (FlintArenaAt arenaPtr ar0.clearRetired ⋆ (MemDom ar0.retired ⋆ R)) m :=
    fperm% (arena_enter_frame hm)
  have hwf1 : ar0.clearRetired.Wf := ArenaState.Wf.clearRetired hwf0
  have hroom24 : 24 ≤ ar0.clearRetired.cap - ar0.clearRetired.top :=
    Nat.le_trans (by decide : 24 ≤ 40) hroom
  obtain ⟨_, h2⟩ := arena_alloc_step (al := 24) hwf1 hroom24 h1
  let ar1 := ar0.clearRetired.bump 24
  have hwf2 : ar1.Wf := ArenaState.Wf.bump hwf1 hroom24 (by decide)
  have h2' : (FlintArenaAt arenaPtr ar1 ⋆
      (region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 24 ⋆ MemDom ar0.retired ⋆ R))
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar0.top + 24))) := by
    change (FlintArenaAt arenaPtr ar1 ⋆
      region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 24 ⋆ (MemDom ar0.retired ⋆ R))
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar0.top + 24))) at h2
    fperm h2
  have hle2 : 16 ≤ ar1.cap - ar1.top := by
    dsimp [ar1, ArenaState.bump, ArenaState.clearRetired]
    rw [← Nat.sub_sub]
    exact Nat.le_sub_of_add_le hroom
  obtain ⟨_, h3⟩ := arena_alloc_step (al := 16) hwf2 hle2 h2'
  let ar2 := ar1.bump 16
  have hwf3 : ar2.Wf := ArenaState.Wf.bump hwf2 hle2 (by decide)
  have h3' : (FlintArenaAt arenaPtr ar2 ⋆ region (ar1.bufPtr + BitVec.ofNat 64 ar1.top) 16 ⋆
      (region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 24 ⋆ MemDom ar0.retired ⋆ R))
      (storeMem (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar0.top + 24)))
        i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar1.top + 16))) := by
    change (FlintArenaAt arenaPtr ar2 ⋆ region (ar1.bufPtr + BitVec.ofNat 64 ar1.top) 16 ⋆
      (region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 24 ⋆ MemDom ar0.retired ⋆ R)) _ at h3
    exact h3
  have h4 := arena_absorb_region (by decide : 16 ≤ 2 ^ 64) h3'
  let ar3 := ar2.retire (inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) 16)
  have h4' : (FlintArenaAt arenaPtr ar3 ⋆ MemDom (inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 24)
      ⋆ MemDom ar0.retired ⋆ R)
      (storeMem (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar0.top + 24)))
        i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar1.top + 16))) := by
    rw [region_eq_memDom (by decide : 24 ≤ 2 ^ 64)] at h4
    change (FlintArenaAt arenaPtr ar3 ⋆
      (MemDom (inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 24) ⋆ MemDom ar0.retired ⋆ R)) _ at h4
    fperm h4
  have hcov : ∀ k, (inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 24 k ∨ ar3.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar3.top - ar0.top) k := by
    intro k
    have hsum : ar3.top - ar0.top = 24 + 16 := by
      dsimp [ar3, ar2, ar1, ArenaState.retire, ArenaState.bump, ArenaState.clearRetired]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hptr : ar1.bufPtr + BitVec.ofNat 64 ar1.top =
        ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 24 := by
      dsimp [ar1, ArenaState.bump, ArenaState.clearRetired]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hsum, inRange_add_iff (by decide : 24 + 16 ≤ 2 ^ 64)]
    dsimp only [ar3, ar2, ArenaState.retire, ArenaState.bump]
    rw [hptr]
    dsimp only [ar1, ArenaState.bump, ArenaState.clearRetired]
    simp
  obtain ⟨_, h5⟩ := arena_release_frame (ar0 := ar0) (arF := ar3) (ArenaState.Wf.retire hwf3)
    rfl rfl
    (by dsimp [ar3, ar2, ar1, ArenaState.retire, ArenaState.bump, ArenaState.clearRetired]
        rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
    hcov h4'
  exact ⟨_, h5⟩

theorem flint_poly_aliasing_mono_smoke (st st1 st2 : PoolState) (ar ar1 ar2 : ArenaState)
    (resPtr bPtr : BitVec 64) (A B : FmpzPoly) (alloc : Nat) (dRes : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hP1 : st.Extends st1) (hP2 : st1.Extends st2)
    (hA1 : ar.Extends ar1) (hA2 : ar1.Extends ar2)
    (hm : (WithDom (FmpzPolyAtCap st resPtr A alloc) dRes ⋆ FmpzPolyAt st bPtr B ⋆ R) m) :
    st.Extends st2 ∧ ar.Extends ar2 ∧
    FmpzPolyReads st2 m resPtr A ∧ FmpzPolyReads st2 m bPtr B := by
  obtain ⟨_, hpre⟩ := fmpzPolyBinPre_inplace_l hm
  obtain ⟨hrA, hrB⟩ := fmpzPolyBinPre_reads hpre
  refine ⟨by pool_mono, by pool_mono, by pool_mono, by pool_mono⟩

#assert_std3 ca_cert_phi_mul_wp_kit
#assert_std3 ca_cert_ball_nonzero_wp_kit
#assert_std3 ca_cert_bi_pow_wp_kit
#assert_std3 mag_set_ui_2exp_si_wp_kit
#assert_std3 fjoin_fwd_smoke
#assert_std3 flint_arena_mark_release_smoke
#assert_std3 flint_poly_aliasing_mono_smoke
#assert_std3 LeanQbe.T.Examples.Flint.Proofs.arena_alloc_step
#assert_std3 LeanQbe.T.Examples.Flint.Proofs.arena_enter_frame
#assert_std3 LeanQbe.T.Examples.Flint.Proofs.arena_release_frame
#assert_std3 LeanQbe.T.Examples.Flint.Proofs.arena_absorb_array64
#assert_std3 LeanQbe.T.Examples.Flint.Proofs.fmpzPolyBinPre_reads
#assert_std3 LeanQbe.T.Examples.Flint.Proofs.fmpzPolyBinPre_to_res

end LeanQbeTest.T.FrameCalcFlintKitTest
