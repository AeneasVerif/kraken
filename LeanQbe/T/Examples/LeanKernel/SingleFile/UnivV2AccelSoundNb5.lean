/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5Recog
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 NativeBin 5-Arg & 4-Arg Functional Soundness (`SingleFile/UnivV2AccelSoundNb5`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**) complete verification of the V2
NativeBin proof-gate, execution, and callback functions in `KernelV2.lean`:

1. **5-Arg `.data.rel.ro` NativeBin WPs:**
   - `lk_sf_v2_nb5_check_proof_wp` (rebuilds `NativeBinWp` from pinned `ba_mk_name` + `(64, 128)`
     Pass-1 Plain proof-gate!)
   - `lk_sf_v2_nb5_run_bin_wp` (allocs buffers, `callInd` `ent->fn_ptr`, frees all 3, `NatLit rc`)
   - `lk_sf_v2_native_bin5_cb_wp` (full callback incl. `nctx->pins` scan for `"ByteArray.mk"`,
     `lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`, proof-gate, and native run!)
2. **4-Arg Fallback Path WPs:**
   - `lk_sf_v2_nb_check_proof_wp`, `lk_sf_v2_nb_cb_gates_wp`, `lk_sf_v2_native_bin_cb_wp`
3. **Unconditional Kissat (`[bvSolveVerifiedBin]`) `DefEq` Soundness:**
   - `v2Nb5_cb_sound_bvSolve_bounded8`, `lk_sf_v2_native_bin5_cb_defEq_sound`, and
     `lk_sf_v2_native_bin_cb_defEq_sound` (reusing `bvSolve_universal_qbe3WpSingleton` +
     `bvSolve_universal_alignedSlabIndep_uncond`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDeclProofs
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open TypeChecker.Spec TypeChecker.EngineWpState TypeChecker.EngineProofs
open Accel.Qbe3WpKernelSound
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.NativeBinCb SingleFile.NativeBinMulti
open SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.UnivModeVRootedCbSafeKissat SingleFile.UnivV2AccelSoundBase
open SingleFile.UnivV2AccelSoundNb5Recog
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelSoundNb5 leaked arch imports: {arch.toList}"

private theorem bv64_mul_eq (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) :
    i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hfit]

private theorem roLoad_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (hm : (cell64 p v ⋆ R) (roLoadMem ro.mem m)) : loadVal (roLoadMem ro.mem m) i64 p = some v :=
  loadVal_cell64 hm

private theorem wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {f : Arg Val i64} {as bs : List Ty} {xs : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {P : Post bs}
    (h : Ψ f.val as bs (vals xs) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (Expr.callInd f xs k) m :=
  ⟨P, fun _ _ _ _ => False, h, hk, fun _ _ _ _ hf => False.elim hf⟩

private theorem v2Oom_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m k1)
    (himp : ∀ m', k1 m' → k2 m') : sfPropOomToWctx wctx err m k2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases h15 : err = 15#32
  · rw [ite_eq_left h15] at h ⊢
    rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => himp m' (hk m' hm')⟩
  · rw [ite_eq_right h15] at h ⊢; exact himp m h

private theorem wpRoInd_cmp_eq64_branch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {v c : BitVec 64} {ht he : Expr Val Cont rs} {m : Mem 64}
    (h1 : v = c → wpRoInd ro Γ Ψ Q X ht m) (h2 : v ≠ c → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var v, Arg.imm c, ()))
        fun p => Expr.jnz (Arg.var p.1) ht he) m := by
  by_cases hvc : v = c
  · subst hvc
    refine ⟨fun _ => h1 rfl, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc
  · refine ⟨fun hc => ?_, fun _ => h2 hvc⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hvc] at hc

private theorem wpRoInd_cmp_eq32_branch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {v c : BitVec 32} {ht he : Expr Val Cont rs} {m : Mem 64}
    (h1 : v = c → wpRoInd ro Γ Ψ Q X ht m) (h2 : v ≠ c → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var v, Arg.imm c, ()))
        fun p => Expr.jnz (Arg.var p.1) ht he) m := by
  by_cases hvc : v = c
  · subst hvc
    refine ⟨fun _ => h1 rfl, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc
  · refine ⟨fun hc => ?_, fun _ => h2 hvc⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hvc] at hc

private theorem wpRoInd_cmp_ne32_branch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {v c : BitVec 32} {ht he : Expr Val Cont rs} {m : Mem 64}
    (h1 : v ≠ c → wpRoInd ro Γ Ψ Q X ht m) (h2 : v = c → wpRoInd ro Γ Ψ Q X he m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var v, Arg.imm c, ()))
        fun p => Expr.jnz (Arg.var p.1) ht he) m := by
  by_cases hvc : v = c
  · subst hvc
    refine ⟨fun hc => ?_, fun _ => h2 rfl⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits] at hc
  · refine ⟨fun _ => h1 hvc, fun hc => ?_⟩
    simp [Arg.val, liftCmp, CmpOp.evalBits, hvc] at hc

private theorem wpRoInd_oom_store32 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {wctx : BitVec 64} {k : Expr Val Cont rs} {m : Mem 64}
    {K : Mem 64 → Prop} (hoom : sfPropOomToWctx wctx 15#32 m K)
    (hk : ∀ m', K m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var wctx, Arg.imm 64#64, ()))
        fun p => Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p.1) k) m := by
  dsimp only [sfPropOomToWctx] at hoom; simp only [↓reduceIte] at hoom
  rcases hoom with ⟨old, R, hm, hk0⟩
  have ⟨hs1, hs2⟩ := store_cell (t := i32) 1#32 (by decide) hm
  exact ⟨hs1, hk _ (hk0 _ hs2)⟩

private theorem wpRoInd_add64_load64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base off v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    {m : Mem 64} (hld : loadVal (roLoadMem ro.mem m) i64 (base + off) = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm off, ()))
        fun p => Expr.load i64 (Arg.var p.1) k) m :=
  ⟨v, hld, hk⟩

public section

/-! ## 1. `lk_sf_v2_nb5_check_proof` & `lk_sf_v2_nb5_run_bin` WPs -/

/-- Exact CPS contract for `lk_sf_v2_nb5_check_proof(rt, wctx, nctx, e, ba_mk_name)`:
rebuilds `NativeBinWp a_sym (ByteArray.mk b0_nat) (ByteArray.mk b1_nat) a_w` using pinned
`ba_mk_name` and invokes `lk_sf_v2_nb_verify_exp_ty` at `(64, 128)` Pass-1 Plain! -/
@[expose] def lkSfV2Nb5CheckProofSpec
    (S_get : Spec [i64, i32] [i64]) (S_inc : Spec [i64] [])
    (S_mkConst : Spec [i64, i64, i64] [i64]) (S_mkBNat : Spec [i64, i64, i64] [i64])
    (S_mkApp : Spec [i64, i64, i64] [i64]) (S_dec : Spec [i64, i64] [i32])
    (S_ver : Spec [i64, i64, i64, i64] [i32]) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, wctx, nctx, e, baMkName, ()) m Q _ =>
    ∃ (trBuf singH idx wpHead : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆
       cell64 trBuf idx ⋆ cell64 (singH + idx * 8#64) wpHead ⋆ R0) m ∧
      if wpHead = 0#64 ∨ baMkName = 0#64 then Q (0#32, ()) m
      else lkCps S_get (e, 0#32, ()) (fun (e1, ()) m1 =>
        lkCps S_get (e1, 1#32, ()) (fun (aW, ()) m2 =>
        lkCps S_get (e1, 0#32, ()) (fun (e2, ()) m3 =>
        lkCps S_get (e2, 0#32, ()) (fun (e3, ()) m4 =>
        lkCps S_get (e3, 0#32, ()) (fun (e4, ()) m5 =>
        lkCps S_get (e4, 1#32, ()) (fun (aSym, ()) m6 =>
        lkCps S_inc (baMkName, ()) (fun () m7 =>
        lkCps S_mkConst (rt, baMkName, 1#64, ()) (fun (baMk, ()) m8 =>
          if baMk = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#32, ()) m9
          else ∃ (b0Nat : BitVec 64) (Rb0 : Mem 64 → Prop),
            (cell64 (trBuf + 8#64) b0Nat ⋆ Rb0) m8 ∧
            lkCps S_mkBNat (rt, baMk, b0Nat, ()) (fun (eB0, ()) m9 =>
              if eB0 = 0#64 then sfPropOomToWctx wctx 15#32 m9 fun m10 =>
                lkCps S_dec (rt, baMk, ()) (fun _ m11 => Q (0#32, ()) m11) m10
              else ∃ (b1Nat : BitVec 64) (Rb1 : Mem 64 → Prop),
                (cell64 (trBuf + 16#64) b1Nat ⋆ Rb1) m9 ∧
                lkCps S_mkBNat (rt, baMk, b1Nat, ()) (fun (eB1, ()) m10 =>
                  if eB1 = 0#64 then sfPropOomToWctx wctx 15#32 m10 fun m11 =>
                    lkCps S_dec (rt, eB0, ()) (fun _ m12 =>
                    lkCps S_dec (rt, baMk, ()) (fun _ m13 => Q (0#32, ()) m13) m12) m11
                  else lkCps S_inc (wpHead, ()) (fun () m11 =>
                    lkCps S_inc (aSym, ()) (fun () m12 =>
                    lkCps S_mkApp (rt, wpHead, aSym, ()) (fun (p1, ()) m13 =>
                      if p1 = 0#64 then sfPropOomToWctx wctx 15#32 m13 fun m14 =>
                        lkCps S_dec (rt, eB1, ()) (fun _ m15 =>
                        lkCps S_dec (rt, eB0, ()) (fun _ m16 =>
                        lkCps S_dec (rt, baMk, ()) (fun _ m17 => Q (0#32, ()) m17) m16) m15) m14
                      else lkCps S_mkApp (rt, p1, eB0, ()) (fun (p2, ()) m14 =>
                        if p2 = 0#64 then sfPropOomToWctx wctx 15#32 m14 fun m15 =>
                          lkCps S_dec (rt, eB1, ()) (fun _ m16 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m17 =>
                          lkCps S_dec (rt, baMk, ()) (fun _ m18 => Q (0#32, ()) m18) m17) m16) m15
                        else lkCps S_mkApp (rt, p2, eB1, ()) (fun (p3, ()) m15 =>
                          if p3 = 0#64 then sfPropOomToWctx wctx 15#32 m15 fun m16 =>
                            lkCps S_dec (rt, 1#64, ()) (fun _ m17 =>
                            lkCps S_dec (rt, 1#64, ()) (fun _ m18 =>
                            lkCps S_dec (rt, baMk, ()) (fun _ m19 => Q (0#32, ()) m19) m18) m17) m16
                          else lkCps S_inc (aW, ()) (fun () m16 =>
                            lkCps S_mkApp (rt, p3, aW, ()) (fun (expTy, ()) m17 =>
                              if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m17 fun m18 =>
                                lkCps S_dec (rt, 1#64, ()) (fun _ m19 =>
                                lkCps S_dec (rt, 1#64, ()) (fun _ m20 =>
                                lkCps S_dec (rt, baMk, ())
                                  (fun _ m21 => Q (0#32, ()) m21) m20) m19) m18
                              else lkCps S_ver (rt, wctx, nctx, expTy, ()) (fun (ok, ()) m18 =>
                                lkCps S_dec (rt, 1#64, ()) (fun _ m19 =>
                                lkCps S_dec (rt, 1#64, ()) (fun _ m20 =>
                                lkCps S_dec (rt, baMk, ())
                                  (fun _ m21 => Q (ok, ()) m21) m20) m19) m18) m17) m16) m15) m14)
                      m13) m12) m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lkSfV2Nb5CheckProofSpec_mono
    {S_get : Spec [i64, i32] [i64]} {S_inc : Spec [i64] []}
    {S_mkConst S_mkBNat S_mkApp : Spec [i64, i64, i64] [i64]}
    {S_dec : Spec [i64, i64] [i32]} {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hGtM : SpecMono S_get) (hInM : SpecMono S_inc) (hMcM : SpecMono S_mkConst)
    (hMbM : SpecMono S_mkBNat) (hMaM : SpecMono S_mkApp) (hDcM : SpecMono S_dec)
    (hVrM : SpecMono S_ver) :
    SpecMono (lkSfV2Nb5CheckProofSpec S_get S_inc S_mkConst S_mkBNat S_mkApp S_dec S_ver) := by
  rintro ⟨rt, wctx, nctx, e, baMkName, ⟨⟩⟩ m Q1 Q2 _ _ ⟨trBuf, singH, idx, wpHead, R0, hm0, h⟩ himp
  refine ⟨trBuf, singH, idx, wpHead, R0, hm0, ?_⟩
  by_cases h0 : wpHead = 0#64 ∨ baMkName = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢
  refine lkCps_mono hGtM h fun ⟨e1, ⟨⟩⟩ _ h => lkCps_mono hGtM h fun ⟨aW, ⟨⟩⟩ _ h =>
    lkCps_mono hGtM h fun ⟨e2, ⟨⟩⟩ _ h => lkCps_mono hGtM h fun ⟨e3, ⟨⟩⟩ _ h =>
    lkCps_mono hGtM h fun ⟨e4, ⟨⟩⟩ _ h => lkCps_mono hGtM h fun ⟨aSym, ⟨⟩⟩ _ h =>
    lkCps_mono hInM h fun () _ h => lkCps_mono hMcM h fun ⟨baMk, ⟨⟩⟩ _ h => ?_
  dsimp only at h ⊢
  by_cases c1 : baMk = 0#64
  · rw [ite_eq_left c1] at h ⊢; exact v2Oom_mono h fun _ hq => himp _ _ hq
  rw [ite_eq_right c1] at h ⊢
  rcases h with ⟨b0Nat, Rb0, hmb0, h⟩
  refine ⟨b0Nat, Rb0, hmb0, lkCps_mono hMbM h fun ⟨eB0, ⟨⟩⟩ _ h => ?_⟩; dsimp only at h ⊢
  by_cases c2 : eB0 = 0#64
  · rw [ite_eq_left c2] at h ⊢
    exact v2Oom_mono h fun _ h => lkCps_mono hDcM h fun _ _ hq => himp _ _ hq
  rw [ite_eq_right c2] at h ⊢
  rcases h with ⟨b1Nat, Rb1, hmb1, h⟩
  refine ⟨b1Nat, Rb1, hmb1, lkCps_mono hMbM h fun ⟨eB1, ⟨⟩⟩ _ h => ?_⟩; dsimp only at h ⊢
  by_cases c3 : eB1 = 0#64
  · rw [ite_eq_left c3] at h ⊢
    exact v2Oom_mono h fun _ h => lkCps_mono hDcM h fun _ _ h =>
      lkCps_mono hDcM h fun _ _ hq => himp _ _ hq
  rw [ite_eq_right c3] at h ⊢
  refine lkCps_mono hInM h fun () _ h => lkCps_mono hInM h fun () _ h =>
    lkCps_mono hMaM h fun ⟨p1, ⟨⟩⟩ _ h => ?_; dsimp only at h ⊢
  by_cases c4 : p1 = 0#64
  · rw [ite_eq_left c4] at h ⊢
    exact v2Oom_mono h fun _ h => lkCps_mono hDcM h fun _ _ h =>
      lkCps_mono hDcM h fun _ _ h => lkCps_mono hDcM h fun _ _ hq => himp _ _ hq
  rw [ite_eq_right c4] at h ⊢
  refine lkCps_mono hMaM h fun ⟨p2, ⟨⟩⟩ _ h => ?_; dsimp only at h ⊢
  by_cases c5 : p2 = 0#64
  · rw [ite_eq_left c5] at h ⊢
    exact v2Oom_mono h fun _ h => lkCps_mono hDcM h fun _ _ h =>
      lkCps_mono hDcM h fun _ _ h => lkCps_mono hDcM h fun _ _ hq => himp _ _ hq
  rw [ite_eq_right c5] at h ⊢
  refine lkCps_mono hMaM h fun ⟨p3, ⟨⟩⟩ _ h => ?_; dsimp only at h ⊢
  by_cases c6 : p3 = 0#64
  · rw [ite_eq_left c6] at h ⊢
    exact v2Oom_mono h fun _ h => lkCps_mono hDcM h fun _ _ h =>
      lkCps_mono hDcM h fun _ _ h => lkCps_mono hDcM h fun _ _ hq => himp _ _ hq
  rw [ite_eq_right c6] at h ⊢
  refine lkCps_mono hInM h fun () _ h => lkCps_mono hMaM h fun ⟨expTy, ⟨⟩⟩ _ h => ?_
  dsimp only at h ⊢
  by_cases c7 : expTy = 0#64
  · rw [ite_eq_left c7] at h ⊢
    exact v2Oom_mono h fun _ h => lkCps_mono hDcM h fun _ _ h =>
      lkCps_mono hDcM h fun _ _ h => lkCps_mono hDcM h fun _ _ hq => himp _ _ hq
  rw [ite_eq_right c7] at h ⊢
  exact lkCps_mono hVrM h fun ⟨ok, ⟨⟩⟩ _ h => lkCps_mono hDcM h fun _ _ h =>
    lkCps_mono hDcM h fun _ _ h => lkCps_mono hDcM h fun _ _ hq => himp _ _ hq

/-- Complete FrameCalc WP for `lk_sf_v2_nb5_check_proof` (`KernelV2`). -/
theorem lk_sf_v2_nb5_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_get : Spec [i64, i32] [i64]} {S_inc : Spec [i64] []}
    {S_mkConst S_mkBNat S_mkApp : Spec [i64, i64, i64] [i64]}
    {S_dec : Spec [i64, i64] [i32]} {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hGtM : SpecMono S_get) (hInM : SpecMono S_inc) (hMcM : SpecMono S_mkConst)
    (hMbM : SpecMono S_mkBNat) (hMaM : SpecMono S_mkApp) (hDcM : SpecMono S_dec)
    (hVrM : SpecMono S_ver)
    (hGt : Γ.Has "lk_ro_ctor_get" S_get) (hInc : Γ.Has "lk_inc" S_inc)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hMc : Γ.Has "lk_expr_mk_const" S_mkConst)
    (hMb : Γ.Has "lk_sf_nb_mk_app_borrowed_nat" S_mkBNat)
    (hMa : Γ.Has "lk_expr_mk_app" S_mkApp) (hDec : Γ.Has "lk_dec" S_dec)
    (hVer : Γ.Has "lk_sf_v2_nb_verify_exp_ty" S_ver) :
    ∀ xs m Q X, lkSfV2Nb5CheckProofSpec S_get S_inc S_mkConst S_mkBNat S_mkApp S_dec S_ver
      xs m Q X → Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_check_proof.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_check_proof]
  rintro ⟨rt, wctx, nctx, e, baMkName, ⟨⟩⟩ m Q X ⟨trBuf, singH, idx, wpHead, R0, hm0, h⟩
  unfold Func.wpRoInd lk_sf_v2_nb5_check_proof_body
  by_cases h0 : wpHead = 0#64 ∨ baMkName = 0#64
  · rw [ite_eq_left h0] at h
    by_cases hw0 : wpHead = 0#64
    · subst hw0; sym => fsteps
    · have hb0 : baMkName = 0#64 := h0.resolve_left hw0; subst hb0; sym => fsteps
  rw [ite_eq_right h0] at h
  have ⟨hwNe, hbNe⟩ := not_or.mp h0; clear h0
  sym => fsteps_nogrp; ftactic =>
  clear hm0
  refine wpRoInd_call_m hGt hGtM h fun ⟨e1, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨aW, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨e2, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨e3, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨e4, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hGt hGtM h fun ⟨aSym, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hInc hInM h fun () m7 h => ?_
  clear hGt hGtM
  refine ⟨fun r m7' => r = (1#64, ()) ∧ m7' = m7, fun _ _ _ _ => False,
    hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hf => False.elim hf⟩
  rintro ⟨nl, ⟨⟩⟩ m7' ⟨hnl, rfl⟩; injection hnl with hnl; subst hnl; clear hNil
  refine wpRoInd_call_m hMc hMcM h fun ⟨baMk, ⟨⟩⟩ m8 h => wpRoInd_cmp_eq64_branch
    (fun c1 => by
      have c1' : baMk = 0#64 := c1
      dsimp only at h; rw [ite_eq_left c1'] at h
      exact wpRoInd_oom_store32 h fun _ hq => hq)
    (fun c1 => ?_)
  have c1' : baMk ≠ 0#64 := c1
  dsimp only at h; rw [ite_eq_right c1'] at h; clear hMc hMcM c1 c1'
  rcases h with ⟨b0Nat, Rb0, hmb0, h⟩
  refine wpRoInd_add64_load64 (loadVal_roLoadMem_of_mem (loadVal_cell64 hmb0))
    (wpRoInd_call_m hMb hMbM h fun ⟨eB0, ⟨⟩⟩ m9 h => wpRoInd_cmp_eq64_branch
      (fun c2 => by
        have c2' : eB0 = 0#64 := c2
        dsimp only at h; rw [ite_eq_left c2'] at h
        exact wpRoInd_oom_store32 h fun _ h =>
          wpRoInd_call_m hDec hDcM h fun _ _ hq => hq)
      (fun c2 => ?_))
  have c2' : eB0 ≠ 0#64 := c2
  dsimp only at h; rw [ite_eq_right c2'] at h; clear hmb0 c2 c2'
  rcases h with ⟨b1Nat, Rb1, hmb1, h⟩
  refine wpRoInd_add64_load64 (loadVal_roLoadMem_of_mem (loadVal_cell64 hmb1))
    (wpRoInd_call_m hMb hMbM h fun ⟨eB1, ⟨⟩⟩ m10 h => wpRoInd_cmp_eq64_branch
      (fun c3 => by
        have c3' : eB1 = 0#64 := c3
        dsimp only at h; rw [ite_eq_left c3'] at h
        exact wpRoInd_oom_store32 h fun _ h =>
          wpRoInd_call_m hDec hDcM h fun _ _ h =>
            wpRoInd_call_m hDec hDcM h fun _ _ hq => hq)
      (fun c3 => ?_))
  have c3' : eB1 ≠ 0#64 := c3
  dsimp only at h; rw [ite_eq_right c3'] at h; clear hmb1 hMb hMbM c3 c3'
  refine wpRoInd_call_m hInc hInM h fun () _ h =>
    wpRoInd_call_m hInc hInM h fun () _ h =>
    wpRoInd_call_m hMa hMaM h fun ⟨p1, ⟨⟩⟩ m13 h => wpRoInd_cmp_eq64_branch
      (fun c4 => by
        have c4' : p1 = 0#64 := c4
        dsimp only at h; rw [ite_eq_left c4'] at h
        exact wpRoInd_oom_store32 h fun _ h =>
          wpRoInd_call_m hDec hDcM h fun _ _ h =>
            wpRoInd_call_m hDec hDcM h fun _ _ h =>
              wpRoInd_call_m hDec hDcM h fun _ _ hq => hq)
      (fun c4 => ?_)
  have c4' : p1 ≠ 0#64 := c4
  dsimp only at h; rw [ite_eq_right c4'] at h; clear c4 c4'
  refine wpRoInd_call_m hMa hMaM h fun ⟨p2, ⟨⟩⟩ m14 h => wpRoInd_cmp_eq64_branch
    (fun c5 => by
      have c5' : p2 = 0#64 := c5
      dsimp only at h; rw [ite_eq_left c5'] at h
      exact wpRoInd_oom_store32 h fun _ h =>
        wpRoInd_call_m hDec hDcM h fun _ _ h =>
          wpRoInd_call_m hDec hDcM h fun _ _ h =>
            wpRoInd_call_m hDec hDcM h fun _ _ hq => hq)
    (fun c5 => ?_)
  have c5' : p2 ≠ 0#64 := c5
  dsimp only at h; rw [ite_eq_right c5'] at h; clear c5 c5'
  refine wpRoInd_call_m hMa hMaM h fun ⟨p3, ⟨⟩⟩ m15 h => wpRoInd_cmp_eq64_branch
    (fun c6 => by
      have c6' : p3 = 0#64 := c6
      dsimp only at h; rw [ite_eq_left c6'] at h
      exact wpRoInd_oom_store32 h fun _ h =>
        wpRoInd_call_m hDec hDcM h fun _ _ h =>
          wpRoInd_call_m hDec hDcM h fun _ _ h =>
            wpRoInd_call_m hDec hDcM h fun _ _ hq => hq)
    (fun c6 => ?_)
  have c6' : p3 ≠ 0#64 := c6
  dsimp only at h; rw [ite_eq_right c6'] at h; clear c6 c6'
  refine wpRoInd_call_m hInc hInM h fun () _ h =>
    wpRoInd_call_m hMa hMaM h fun ⟨expTy, ⟨⟩⟩ m17 h => wpRoInd_cmp_eq64_branch
      (fun c7 => by
        have c7' : expTy = 0#64 := c7
        dsimp only at h; rw [ite_eq_left c7'] at h
        exact wpRoInd_oom_store32 h fun _ h =>
          wpRoInd_call_m hDec hDcM h fun _ _ h =>
            wpRoInd_call_m hDec hDcM h fun _ _ h =>
              wpRoInd_call_m hDec hDcM h fun _ _ hq => hq)
      (fun c7 => ?_)
  have c7' : expTy ≠ 0#64 := c7
  dsimp only at h; rw [ite_eq_right c7'] at h; clear c7 c7' hInc hInM hMa hMaM
  exact wpRoInd_call_m hVer hVrM h fun ⟨ok, ⟨⟩⟩ _ h =>
    wpRoInd_call_m hDec hDcM h fun _ _ h =>
      wpRoInd_call_m hDec hDcM h fun _ _ h =>
        wpRoInd_call_m hDec hDcM h fun _ _ hq => hq

/-- Exact CPS contract for `lk_sf_v2_nb5_run_bin(rt, wctx, nctx)`: allocates `(b0, b1, work)`
buffers, invokes `.data.rel.ro` `ent->fn_ptr` via `callInd`, frees all 3 buffers, and builds
`NatLit rc` via `lk_nat_from_u64` + `lk_cpp0_mk_nat_lit_expr`! -/
@[expose] def lkSfV2Nb5RunBinSpec (ro : RoState) (Ψ : CodeSpecEnv)
    (S_allocCp : Spec [i64, i64, i64] [i64]) (S_allocWork : Spec [i64, i64] [i64])
    (S_free : Spec [i64, i64] []) (S_natU64 : Spec [i64, i64] [i64])
    (S_mkNatLit : Spec [i64, i64] [i64]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, wctx, nctx, ()) m Q _ =>
    ∃ (trBuf tbl idx b0N b0L b1L wcap : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 40#64) trBuf ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆
       cell64 (trBuf + 24#64) b0L ⋆ cell64 (trBuf + 32#64) b1L ⋆
       cell64 (trBuf + 40#64) wcap ⋆ R0) m ∧
      lkCps S_allocCp (rt, b0N, trBuf + 24#64, ()) (fun (b0Raw, ()) m1 =>
        if b0Raw = 0#64 then sfPropOomToWctx wctx 15#32 m1 fun m2 => Q (0#64, ()) m2
        else ∃ (b1N : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (trBuf + 16#64) b1N ⋆ R1) m1 ∧
          lkCps S_allocCp (rt, b1N, trBuf + 32#64, ()) (fun (b1Raw, ()) m2 =>
            if b1Raw = 0#64 then lkCps S_free (rt, b0Raw, ()) (fun () m3 =>
              sfPropOomToWctx wctx 15#32 m3 fun m4 => Q (0#64, ()) m4) m2
            else lkCps S_allocWork (rt, wcap, ()) (fun (workRaw, ()) m3 =>
              if workRaw = 0#64 then lkCps S_free (rt, b1Raw, ()) (fun () m4 =>
                lkCps S_free (rt, b0Raw, ()) (fun () m5 =>
                  sfPropOomToWctx wctx 15#32 m5 fun m6 => Q (0#64, ()) m6) m4) m3
              else ∃ (fnPtr : BitVec 64) (Rf : Mem 64 → Prop),
                (cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆ Rf) (roLoadMem ro.mem m3) ∧
                Ψ fnPtr [i64, i64, i64, i64, i64, i64] [i64]
                  (b0Raw, b0L, b1Raw, b1L, workRaw, wcap, ()) m3
                  (fun (rc, ()) m4 =>
                    lkCps S_free (rt, workRaw, ()) (fun () m5 =>
                    lkCps S_free (rt, b1Raw, ()) (fun () m6 =>
                    lkCps S_free (rt, b0Raw, ()) (fun () m7 =>
                    lkCps S_natU64 (rt, rc, ()) (fun (rcNat, ()) m8 =>
                      if rcNat = 0#64 then
                        sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9
                      else lkCps S_mkNatLit (rt, rcNat, ()) (fun (outE, ()) m9 =>
                        if outE = 0#64 then
                          sfPropOomToWctx wctx 15#32 m9 fun m10 => Q (0#64, ()) m10
                        else Q (outE, ()) m9) m8) m7) m6) m5) m4)
                  (fun _ _ _ _ => False)) m2) m1) m

theorem lkSfV2Nb5RunBinSpec_mono {ro : RoState} {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_allocWork : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_natU64 S_mkNatLit : Spec [i64, i64] [i64]}
    (hAcM : SpecMono S_allocCp) (hAwM : SpecMono S_allocWork) (hFrM : SpecMono S_free)
    (hNuM : SpecMono S_natU64) (hNlM : SpecMono S_mkNatLit) :
    SpecMono (lkSfV2Nb5RunBinSpec ro Ψ S_allocCp S_allocWork S_free S_natU64 S_mkNatLit) := by
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0, h⟩ himp
  refine ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0,
    lkCps_mono hAcM h fun ⟨b0Raw, ⟨⟩⟩ _ h => ?_⟩; dsimp only at h ⊢
  by_cases c1 : b0Raw = 0#64
  · rw [ite_eq_left c1] at h ⊢; exact v2Oom_mono h fun _ hq => himp _ _ hq
  rw [ite_eq_right c1] at h ⊢; rcases h with ⟨b1N, R1, hm1, h⟩
  refine ⟨b1N, R1, hm1, lkCps_mono hAcM h fun ⟨b1Raw, ⟨⟩⟩ _ h => ?_⟩; dsimp only at h ⊢
  by_cases c2 : b1Raw = 0#64
  · rw [ite_eq_left c2] at h ⊢
    exact lkCps_mono hFrM h fun () _ h => v2Oom_mono h fun _ hq => himp _ _ hq
  rw [ite_eq_right c2] at h ⊢
  refine lkCps_mono hAwM h fun ⟨workRaw, ⟨⟩⟩ _ h => ?_; dsimp only at h ⊢
  by_cases c3 : workRaw = 0#64
  · rw [ite_eq_left c3] at h ⊢
    exact lkCps_mono hFrM h fun () _ h => lkCps_mono hFrM h fun () _ h =>
      v2Oom_mono h fun _ hq => himp _ _ hq
  rw [ite_eq_right c3] at h ⊢; rcases h with ⟨fnPtr, Rf, hfn, hΨ⟩
  refine ⟨fnPtr, Rf, hfn, hΨM fnPtr _ _ _ _ _ _ _ _ hΨ fun ⟨rc, ⟨⟩⟩ _ h => ?_⟩
  refine lkCps_mono hFrM h fun () _ h => lkCps_mono hFrM h fun () _ h =>
    lkCps_mono hFrM h fun () _ h => lkCps_mono hNuM h fun ⟨rcNat, ⟨⟩⟩ _ h => ?_
  dsimp only at h ⊢
  by_cases c4 : rcNat = 0#64
  · rw [ite_eq_left c4] at h ⊢; exact v2Oom_mono h fun _ hq => himp _ _ hq
  rw [ite_eq_right c4] at h ⊢
  refine lkCps_mono hNlM h fun ⟨outE, ⟨⟩⟩ _ h => ?_; dsimp only at h ⊢
  by_cases c5 : outE = 0#64
  · rw [ite_eq_left c5] at h ⊢; exact v2Oom_mono h fun _ hq => himp _ _ hq
  · rw [ite_eq_right c5] at h ⊢; exact himp _ _ h

/-- Complete FrameCalc WP for `lk_sf_v2_nb5_run_bin` (`KernelV2`). -/
theorem lk_sf_v2_nb5_run_bin_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_allocCp : Spec [i64, i64, i64] [i64]} {S_allocWork : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_natU64 S_mkNatLit : Spec [i64, i64] [i64]}
    (hAcM : SpecMono S_allocCp) (hAwM : SpecMono S_allocWork) (hFrM : SpecMono S_free)
    (hNuM : SpecMono S_natU64) (hNlM : SpecMono S_mkNatLit)
    (hAc : Γ.Has "lk_sf_nb_alloc_copy_buf" S_allocCp)
    (hAw : Γ.Has "lk_sf_nb_alloc_zero_work" S_allocWork)
    (hFree : Γ.Has "c0_mheap_free" S_free) (hNu : Γ.Has "lk_nat_from_u64" S_natU64)
    (hNl : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkNatLit) :
    ∀ xs m Q X, lkSfV2Nb5RunBinSpec ro Ψ S_allocCp S_allocWork S_free S_natU64 S_mkNatLit
      xs m Q X → Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_run_bin.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_run_bin]
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X ⟨trBuf, tbl, idx, b0N, b0L, b1L, wcap, R0, hm0, hAc0⟩
  unfold Func.wpRoInd lk_sf_v2_nb5_run_bin_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAc hAcM hAc0 fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_
  clear hm0; dsimp only at h1 ⊢
  by_cases hb0 : b0Raw = 0#64
  · rw [ite_eq_left hb0] at h1; subst hb0
    dsimp only [sfPropOomToWctx] at h1; simp only [↓reduceIte] at h1
    rcases h1 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hb0] at h1; rcases h1 with ⟨b1N, R1, hm1, hAc1⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAc hAcM hAc1 fun ⟨b1Raw, ⟨⟩⟩ m2 h2 => ?_
  clear hm1 hAc hAcM; dsimp only at h2 ⊢
  by_cases hb1 : b1Raw = 0#64
  · rw [ite_eq_left hb1] at h2; subst hb1; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h2 fun () m3 h3 => ?_
      dsimp only [sfPropOomToWctx] at h3; simp only [↓reduceIte] at h3
      rcases h3 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hb1] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hAw hAwM h2 fun ⟨workRaw, ⟨⟩⟩ m3 h3 => ?_
  clear hAw hAwM; dsimp only at h3 ⊢
  by_cases hw0 : workRaw = 0#64
  · rw [ite_eq_left hw0] at h3; subst hw0; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h3 fun () m4 h4 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_
      dsimp only [sfPropOomToWctx] at h5; simp only [↓reduceIte] at h5
      rcases h5 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hw0] at h3; rcases h3 with ⟨fnPtr, Rf, hfnRo, hPsi⟩
  have hfnLoad : loadVal (roLoadMem ro.mem m3) i64 (tbl + idx * 40#64 + 16#64) = some fnPtr :=
    roLoad_cell64 hfnRo
  clear hfnRo; sym => fsteps; ftactic =>
  refine FC.Head.head_wpRoInd_load rfl hfnLoad ?_
  refine wpRoInd_callInd_m hPsi fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h4 fun () m5 h5 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h5 fun () m6 h6 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h6 fun () m7 h7 => ?_
  clear hFree hFrM; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hNu hNuM h7 fun ⟨rcNat, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  clear hNu hNuM
  by_cases hrn : rcNat = 0#64
  · rw [ite_eq_left hrn] at h8; subst hrn
    dsimp only [sfPropOomToWctx] at h8; simp only [↓reduceIte] at h8
    rcases h8 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hrn] at h8; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hNl hNlM h8 fun ⟨outE, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases ho : outE = 0#64
  · rw [ite_eq_left ho] at h9; subst ho
    dsimp only [sfPropOomToWctx] at h9; simp only [↓reduceIte] at h9
    rcases h9 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right ho] at h9; sym => fsteps

/-! ## 2. `lk_sf_v2_native_bin5_cb` Full 5-Arg Callback WP (Incl. `"ByteArray.mk"` Pin Scan!) -/

/-- Recursive loop contract for the `"ByteArray.mk"` pin-scan loop inside
`lk_sf_v2_native_bin5_cb`: scans `pins[idx..numPins)` (32-byte stride) with
`lk_sf_v2_is_ba_mk_name`, passing the found `ba_mk_name` (or `0#64`) to `K`. -/
@[expose] def lkSfV2Nb5PinScanLoopSpec (S_baMk : Spec [i64] [i32])
    (nctx pins numPins : BitVec 64) :
    Nat → List (BitVec 64) → Mem 64 → (BitVec 64 → Mem 64 → Prop) → Prop
  | _, [], m, K =>
    (∃ Rn, (cell64 (nctx + 16#64) numPins ⋆ Rn) m) ∧ K 0#64 m
  | idx, nmObj :: rest, m, K =>
    (∃ Rn Rp, (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) numPins ⋆ Rn) m ∧
      (cell64 (pins + BitVec.ofNat 64 (idx * 32)) nmObj ⋆ Rp) m) ∧
    lkCps S_baMk (nmObj, ()) (fun (ok, ()) m1 =>
      if ok ≠ 0#32 then
        ∃ Rn1 Rp1, (cell64 (nctx + 8#64) pins ⋆ Rn1) m1 ∧
          (cell64 (pins + BitVec.ofNat 64 (idx * 32)) nmObj ⋆ Rp1) m1 ∧
          K nmObj m1
      else lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins numPins (idx + 1) rest m1 K) m

private theorem lkSfV2Nb5PinScanLoopSpec_mono {S_baMk : Spec [i64] [i32]} (hBaM : SpecMono S_baMk)
    {nctx pins numPins : BitVec 64} {idx : Nat} {nms : List (BitVec 64)} {m : Mem 64}
    {K1 K2 : BitVec 64 → Mem 64 → Prop}
    (h : lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins numPins idx nms m K1)
    (hK : ∀ b m', K1 b m' → K2 b m') :
    lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins numPins idx nms m K2 := by
  induction nms generalizing idx m with
  | nil => exact ⟨h.1, hK 0#64 m h.2⟩
  | cons nm rest ih =>
    refine ⟨h.1, lkCps_mono hBaM h.2 fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_⟩; dsimp only at h1 ⊢
    by_cases hok : ok ≠ 0#32
    · rw [ite_eq_left hok] at h1 ⊢
      rcases h1 with ⟨Rn1, Rp1, h1a, h1b, hk⟩
      exact ⟨Rn1, Rp1, h1a, h1b, hK nm m1 hk⟩
    · rw [ite_eq_right hok] at h1 ⊢; exact ih h1

/-- Complete all-branch CPS contract for `lk_sf_v2_native_bin5_cb(rt, wctx, e, nctx, eval_wp_name)`.
-/
@[expose] def lkSfV2NativeBin5CbSpec
    (S_recog : Spec [i64, i64, i64, i64, i64] [i32]) (S_baMk : Spec [i64] [i32])
    (S_std3 : Spec [i64, i64, i64] [i32]) (S_pin : Spec [i64, i64, i64, i64] [i32])
    (S_chkPrf : Spec [i64, i64, i64, i64, i64] [i32]) (S_runBin : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, nctx, evalWpName, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evalWpName = 0#64 then Q (0#64, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64)
          (Rm : Mem 64 → Prop),
        (lkSfNativeBinCtxMem nctx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
          mrd fl rsv ⋆ Rm) m ∧
        if tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
           (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 then Q (0#64, ()) m
        else lkCps S_recog (e, evalWpName, tbl, nEnt, trBuf, ()) (fun (ok, ()) m1 =>
          if ok = 0#32 then Q (0#64, ()) m1
          else ∃ (nEnt1 singH1 idx shVal : BitVec 64) (Rs1 : Mem 64 → Prop),
            (cell64 (nctx + 32#64) nEnt1 ⋆ cell64 (nctx + 48#64) singH1 ⋆ cell64 trBuf idx ⋆
             (if idx.ult nEnt1 = true then cell64 (singH1 + idx * 8#64) shVal else emp) ⋆ Rs1) m1 ∧
            if ¬ (idx.ult nEnt1 = true) ∨ shVal = 0#64 then Q (0#64, ()) m1
            else ∃ (pins1 nPins1 : BitVec 64) (nms : List (BitVec 64)),
              nms.length = nPins1.toNat ∧ nPins1.toNat * 32 < 2 ^ 64 ∧
              lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins1 nPins1 0 nms m1 fun baMkName m2 =>
                if baMkName = 0#64 then Q (0#64, ()) m2
                else ∃ (proofE : BitVec 64) (Rp2 : Mem 64 → Prop),
                  (cell64 (trBuf + 48#64) proofE ⋆ Rp2) m2 ∧
                  lkCps S_std3 (rt, env, proofE, ()) (fun (stdOk, ()) m3 =>
                    if stdOk = 0#32 then Q (0#64, ()) m3
                    else ∃ (pins3 nPins3 : BitVec 64) (Rp3 : Mem 64 → Prop),
                      (cell64 (nctx + 8#64) pins3 ⋆ cell64 (nctx + 16#64) nPins3 ⋆ Rp3) m3 ∧
                      lkCps S_pin (rt, env, pins3, nPins3, ()) (fun (pinOk, ()) m4 =>
                        if pinOk = 0#32 then Q (0#64, ()) m4
                        else lkCps S_chkPrf (rt, wctx, nctx, e, baMkName, ()) (fun (prfOk, ()) m5 =>
                          if prfOk = 0#32 then Q (0#64, ()) m5
                          else lkCps S_runBin (rt, wctx, nctx, ()) Q m5) m4) m3) m2) m

theorem lkSfV2NativeBin5CbSpec_mono
    {S_recog : Spec [i64, i64, i64, i64, i64] [i32]} {S_baMk : Spec [i64] [i32]}
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hBaM : SpecMono S_baMk) (hStM : SpecMono S_std3)
    (hPnM : SpecMono S_pin) (hCpM : SpecMono S_chkPrf) (hRbM : SpecMono S_runBin) :
    SpecMono (lkSfV2NativeBin5CbSpec S_recog S_baMk S_std3 S_pin S_chkPrf S_runBin) := by
  rintro ⟨rt, wctx, e, nctx, evalWpName, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2NativeBin5CbSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evalWpName = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, upEnv, R0, hm0, h⟩
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64; · rw [ite_eq_left he] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he] at h ⊢
  rcases h with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv,
    Rm, hmM, h⟩
  refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv, Rm, hmM, ?_⟩
  by_cases hb : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono hRcM h fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right hok] at h1 ⊢
  rcases h1 with ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, h1b⟩
  refine ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, ?_⟩
  by_cases hsh : ¬ (idx.ult nEnt1 = true) ∨ shVal = 0#64
  · rw [ite_eq_left hsh] at h1b ⊢; exact himp _ _ h1b
  rw [ite_eq_right hsh] at h1b ⊢
  rcases h1b with ⟨pins1, nPins1, nms, hlen, hfit, hscan⟩
  refine ⟨pins1, nPins1, nms, hlen, hfit,
    lkSfV2Nb5PinScanLoopSpec_mono hBaM hscan fun baMkName m2 h2 => ?_⟩
  by_cases hba : baMkName = 0#64; · rw [ite_eq_left hba] at h2 ⊢; exact himp _ _ h2
  rw [ite_eq_right hba] at h2 ⊢; rcases h2 with ⟨proofE, Rp2, hmp2, hstd⟩
  refine ⟨proofE, Rp2, hmp2, lkCps_mono hStM hstd fun ⟨stdOk, ⟨⟩⟩ m3 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases hso : stdOk = 0#32; · rw [ite_eq_left hso] at h3 ⊢; exact himp _ _ h3
  rw [ite_eq_right hso] at h3 ⊢; rcases h3 with ⟨pins3, nPins3, Rp3, hmp3, hpn⟩
  refine ⟨pins3, nPins3, Rp3, hmp3, lkCps_mono hPnM hpn fun ⟨pinOk, ⟨⟩⟩ m4 h4 => ?_⟩
  dsimp only at h4 ⊢
  by_cases hpo : pinOk = 0#32; · rw [ite_eq_left hpo] at h4 ⊢; exact himp _ _ h4
  rw [ite_eq_right hpo] at h4 ⊢
  refine lkCps_mono hCpM h4 fun ⟨prfOk, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco] at h5 ⊢; exact himp _ _ h5
  · rw [ite_eq_right hco] at h5 ⊢; exact lkCps_mono hRbM h5 fun r m6 hq => himp r m6 hq

/-- Complete FrameCalc WP for `lk_sf_v2_native_bin5_cb` (`KernelV2`). -/
theorem lk_sf_v2_native_bin5_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64, i64] [i32]} {S_baMk : Spec [i64] [i32]}
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hBaM : SpecMono S_baMk) (hStM : SpecMono S_std3)
    (hPnM : SpecMono S_pin) (hCpM : SpecMono S_chkPrf) (hRbM : SpecMono S_runBin)
    (hRecog : Γ.Has "lk_sf_v2_nb5_recognize" S_recog)
    (hBaMk : Γ.Has "lk_sf_v2_is_ba_mk_name" S_baMk)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hChk : Γ.Has "lk_sf_v2_nb5_check_proof" S_chkPrf)
    (hRun : Γ.Has "lk_sf_v2_nb5_run_bin" S_runBin) :
    ∀ xs m Q X, lkSfV2NativeBin5CbSpec S_recog S_baMk S_std3 S_pin S_chkPrf S_runBin xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body xs m Q X := by
  dsimp [lk_sf_v2_native_bin5_cb]
  rintro ⟨rt, wctx, e, nctx, evalWpName, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_native_bin5_cb_body
  dsimp only [lkSfV2NativeBin5CbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 ∨ e = 0#64 ∨ evalWpName = 0#64
  · rw [ite_eq_left h0] at h
    clear hRecog hRcM hBaMk hBaM hStd3 hStM hPin hPnM hChk hCpM hRun hRbM
    dsimp only
    refine wpRoInd_cmp_eq64_branch (fun _ => h) fun hrt =>
      wpRoInd_cmp_eq64_branch (fun _ => h) fun hw =>
      wpRoInd_cmp_eq64_branch (fun _ => h) fun hn =>
      wpRoInd_cmp_eq64_branch (fun _ => h) fun he =>
      wpRoInd_cmp_eq64_branch (fun _ => h) fun hev =>
        absurd ((((h0.resolve_left hrt).resolve_left hw).resolve_left hn).resolve_left he) hev
  rw [ite_eq_right h0] at h
  have ⟨hrt0, r01⟩ := not_or.mp h0; have ⟨hw0, r02⟩ := not_or.mp r01
  have ⟨hn0, r03⟩ := not_or.mp r02; have ⟨he0, hev0⟩ := not_or.mp r03
  clear h0 r01 r02 r03
  rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
  by_cases henv : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left henv] at hbr
    clear hRecog hRcM hBaMk hBaM hStd3 hStM hPin hPnM hChk hCpM hRun hRbM
    by_cases hez : env = 0#64
    · subst hez; simp only [↓reduceIte] at hm0; sym => fsteps_nogrp
    · have hup : upEnv ≠ 0#64 := henv.resolve_left hez
      simp only [hez, ↓reduceIte] at hm0; sym => fsteps_nogrp
  rw [ite_eq_right henv] at hbr
  have ⟨henv0, hupn⟩ := not_or.mp henv
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hupn; subst hup0
  simp only [henv0, ↓reduceIte] at hm0
  rcases hbr with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv,
    Rm, hmM, hbr2⟩
  unfold lkSfNativeBinCtxMem at hmM
  by_cases hb : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64
  · rw [ite_eq_left hb] at hbr2
    clear hRecog hRcM hBaMk hBaM hStd3 hStM hPin hPnM hChk hCpM hRun hRbM henv hupn
    sym => fsteps_nogrp
  rw [ite_eq_right hb] at hbr2
  have ⟨h1, rb1⟩ := not_or.mp hb; have ⟨h2, rb2⟩ := not_or.mp rb1
  have ⟨h3, rb3⟩ := not_or.mp rb2; have ⟨h4, rb4⟩ := not_or.mp rb3
  have ⟨h5, rb5⟩ := not_or.mp rb4; have ⟨h6, rb6⟩ := not_or.mp rb5
  have ⟨h7, h8⟩ := not_or.mp rb6
  have h6F : (1024#64 : BitVec 64).ult nEnt = false := Bool.eq_false_iff.mpr h6
  clear hb rb1 rb2 rb3 rb4 rb5 rb6 henv hupn
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hRecog hRcM hbr2 fun ⟨ok, ⟨⟩⟩ m1 h1r => ?_
  clear hm0 hmM hRecog hRcM; dsimp only at h1r ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h1r; subst hok; exact wpRoInd_cmp_eq32_branch (fun _ => h1r)
      fun h => absurd rfl h
  rw [ite_eq_right hok] at h1r
  rcases h1r with ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, hsh⟩
  by_cases hbad : ¬ (idx.ult nEnt1 = true) ∨ shVal = 0#64
  · rw [ite_eq_left hbad] at hsh
    clear hBaMk hBaM hStd3 hStM hPin hPnM hChk hCpM hRun hRbM
    by_cases hlt : ¬ (idx.ult nEnt1 = true)
    · have hltF : idx.ult nEnt1 = false := Bool.eq_false_iff.mpr hlt
      simp only [hltF, Bool.false_eq_true, ↓reduceIte] at hms1; sym => fsteps_nogrp
    · have hltT : idx.ult nEnt1 = true := Classical.not_not.mp hlt
      have hsv0 : shVal = 0#64 := hbad.resolve_left hlt; subst hsv0
      simp only [hltT, ↓reduceIte] at hms1; sym => fsteps_nogrp
  rw [ite_eq_right hbad] at hsh
  have ⟨hltNN, hsvNe⟩ := not_or.mp hbad
  have hltT : idx.ult nEnt1 = true := Classical.not_not.mp hltNN
  simp only [hltT, ↓reduceIte] at hms1
  rcases hsh with ⟨pins1, nPins1, nms, hlen, hfit, hscan⟩
  clear hbad hltNN
  sym => fsteps_nogrp; ftactic =>
  clear hms1
  let Kpost : BitVec 64 → Mem 64 → Prop := fun baMkName m2 =>
    if baMkName = 0#64 then Q (0#64, ()) m2
    else ∃ (proofE : BitVec 64) (Rp2 : Mem 64 → Prop),
      (cell64 (trBuf + 48#64) proofE ⋆ Rp2) m2 ∧
      lkCps (as := [i64, i64, i64]) (bs := [i32]) S_std3 (rt, env, proofE, PUnit.unit)
        (fun (stdOk, ()) m3 =>
          if stdOk = 0#32 then Q (0#64, ()) m3
          else ∃ (pins3 nPins3 : BitVec 64) (Rp3 : Mem 64 → Prop),
            (cell64 (nctx + 8#64) pins3 ⋆ cell64 (nctx + 16#64) nPins3 ⋆ Rp3) m3 ∧
            lkCps (as := [i64, i64, i64, i64]) (bs := [i32]) S_pin
              (rt, env, pins3, nPins3, PUnit.unit) (fun (pinOk, ()) m4 =>
                if pinOk = 0#32 then Q (0#64, ()) m4
                else lkCps (as := [i64, i64, i64, i64, i64]) (bs := [i32]) S_chkPrf
                  (rt, wctx, nctx, e, baMkName, PUnit.unit) (fun (prfOk, ()) m5 =>
                    if prfOk = 0#32 then Q (0#64, ()) m5
                    else lkCps (as := [i64, i64, i64]) (bs := [i64]) S_runBin
                      (rt, wctx, nctx, PUnit.unit) Q m5) m4) m3) m2
  refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun pi => (pi, ())) (fun pi => nPins1.toNat - pi.toNat)
    (fun pi ml => pi.toNat ≤ nPins1.toNat ∧
      lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins1 nPins1 pi.toNat (nms.drop pi.toNat) ml Kpost)
    (fun _L hL => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hL 0#64 m1 ⟨Nat.zero_le _, hscan⟩)
    fun _L pi ml ⟨hpile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hpile hcur ⊢
  by_cases hpilt : pi.toNat < nPins1.toNat
  · have hult : pi.ult nPins1 = true := by simp [BitVec.ult, hpilt]
    have hdrop : nms.drop pi.toNat = (nms[pi.toNat]'(by omega)) :: nms.drop (pi.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at hcur; rcases hcur with ⟨⟨Rn, Rp, hmn, hmp⟩, hcall⟩
    generalize hnmEq : nms[pi.toNat]'(by omega) = nmObj at hmp hcall
    clear hnmEq
    have hm32 : pi * 32#64 = BitVec.ofNat 64 (pi.toNat * 32) :=
      bv64_mul_eq pi 32 (by decide) (by omega)
    have hmp' : (cell64 (pins1 + pi * 32#64) nmObj ⋆ Rp) ml := by rw [hm32]; exact hmp
    have hpi1 : (pi + 1#64).toNat = pi.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hNext : ∀ m', lkSfV2Nb5PinScanLoopSpec S_baMk nctx pins1 nPins1 (pi.toNat + 1)
        (nms.drop (pi.toNat + 1)) m' Kpost →
        _L (pi + 1#64, ()) m' := fun m' h' =>
      ih (pi + 1#64) m' (by rw [hpi1]; omega) ⟨by rw [hpi1]; omega, by rw [hpi1]; exact h'⟩
    clear hmp ih
    sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_call_m hBaMk hBaM hcall fun ⟨okB, ⟨⟩⟩ m2 h2 => ?_
    clear hmn hmp'; dsimp only at h2 ⊢
    refine wpRoInd_cmp_ne32_branch (fun hokB => ?_) (fun hokB0 => ?_)
    · have hokB' : okB ≠ 0#32 := hokB
      rw [ite_eq_left hokB'] at h2
      rcases h2 with ⟨Rn1, Rp1, hmn1, hmp1, hk⟩
      have hmp1' : (cell64 (pins1 + pi * 32#64) nmObj ⋆ Rp1) m2 := by rw [hm32]; exact hmp1
      have hPinLoad : loadVal (roLoadMem ro.mem m2) i64 (nctx + 8#64) = some pins1 :=
        loadVal_roLoadMem_of_mem (loadVal_cell64 hmn1)
      have hNmLoad : loadVal (roLoadMem ro.mem m2) i64 (pins1 + pi * 32#64) = some nmObj :=
        loadVal_roLoadMem_of_mem (loadVal_cell64 hmp1')
      clear hmp1 hmn1 hmp1' hNext
      dsimp only [Kpost] at hk
      refine wpRoInd_add64_load64 hPinLoad ?_
      have hReadNm : ∀ {k : Val i64 → Expr Val Cont [i64]},
          wpRoInd ro Γ Ψ Q X (k nmObj) m2 →
          wpRoInd ro Γ Ψ Q X
            (Expr.let_ (Op.mk (.mul i64) (Arg.var pi, Arg.imm 32#64, ())) fun p1 =>
              Expr.let_ (Op.mk (.add i64) (Arg.var pins1, Arg.var p1.1, ())) fun p2 =>
                Expr.load i64 (Arg.var p2.1) k) m2 := fun hk0 => ⟨nmObj, hNmLoad, hk0⟩
      refine hReadNm (hJ (nmObj, pi, ()) m2 ?_)
      dsimp only
      refine wpRoInd_cmp_eq64_branch
        (fun hba => by have hba' : nmObj = 0#64 := hba; rw [ite_eq_left hba'] at hk; exact hk)
        fun hba => ?_
      have hba' : nmObj ≠ 0#64 := hba
      rw [ite_eq_right hba'] at hk; rcases hk with ⟨proofE, Rp2, hmp2, hstd⟩
      refine wpRoInd_add64_load64 (loadVal_roLoadMem_of_mem (loadVal_cell64 hmp2)) ?_
      clear hmp2 hReadNm hPinLoad hNmLoad hba hba'
      refine wpRoInd_call_m hStd3 hStM hstd fun ⟨stdOk, ⟨⟩⟩ m3 h3 =>
        wpRoInd_cmp_eq32_branch
          (fun hso => by
            have hso' : stdOk = 0#32 := hso
            dsimp only at h3; rw [ite_eq_left hso'] at h3; exact h3)
          fun hso => ?_
      have hso' : stdOk ≠ 0#32 := hso
      dsimp only at h3; rw [ite_eq_right hso'] at h3
      rcases h3 with ⟨pins3, nPins3, Rp3, hmp3, hpn⟩
      have hp3 : ∃ R, (cell64 (nctx + 8#64) pins3 ⋆ R) m3 := ⟨_, by framecalc using hmp3⟩
      have hn3 : ∃ R, (cell64 (nctx + 16#64) nPins3 ⋆ R) m3 := ⟨_, by framecalc using hmp3⟩
      refine wpRoInd_add64_load64 (loadVal_roLoadMem_of_mem (loadVal_cell64 hp3.choose_spec))
        (wpRoInd_add64_load64 (loadVal_roLoadMem_of_mem (loadVal_cell64 hn3.choose_spec)) ?_)
      clear hmp3 hp3 hn3
      refine wpRoInd_call_m hPin hPnM hpn fun ⟨pinOk, ⟨⟩⟩ m4 h4 =>
        wpRoInd_cmp_eq32_branch
          (fun hpo => by
            have hpo' : pinOk = 0#32 := hpo
            dsimp only at h4; rw [ite_eq_left hpo'] at h4; exact h4)
          fun hpo => ?_
      have hpo' : pinOk ≠ 0#32 := hpo
      dsimp only at h4; rw [ite_eq_right hpo'] at h4
      refine wpRoInd_call_m hChk hCpM h4 fun ⟨prfOk, ⟨⟩⟩ m5 h5 =>
        wpRoInd_cmp_eq32_branch
          (fun hco => by
            have hco' : prfOk = 0#32 := hco
            dsimp only at h5; rw [ite_eq_left hco'] at h5; exact h5)
          fun hco => ?_
      have hco' : prfOk ≠ 0#32 := hco
      dsimp only at h5; rw [ite_eq_right hco'] at h5
      exact wpRoInd_call_m hRun hRbM h5 fun _ _ hq => hq
    · have hokB0' : okB = 0#32 := hokB0
      rw [ite_eq_right (fun hn => hn hokB0')] at h2
      have hgo := hNext m2 h2; clear hNext; exact hgo
  · have hultF : pi.ult nPins1 = false := by simp [BitVec.ult, hpilt]
    have hdropNil : nms.drop pi.toNat = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdropNil] at hcur; rcases hcur with ⟨⟨Rn, hmn⟩, hk0⟩
    dsimp only [Kpost] at hk0; rw [ite_eq_left rfl] at hk0
    clear ih; sym => fsteps_nogrp

/-! ## 3. V2 4-Arg Fallback Path WPs (`lk_sf_v2_nb_{check_proof,cb_gates}` &
`lk_sf_v2_native_bin_cb`) -/

/-- Exact CPS contract for `lk_sf_v2_nb_check_proof(rt, wctx, nctx)` (4-arg fallback, explicit
`(64, 128)` Pass-1 Plain `hooks = NULL` proof-gate via `lk_sf_v2_nb_verify_exp_ty`). -/
@[expose] def lkSfV2NbCheckProofSpec
    (S_isScal : Spec [i64] [i32]) (S_mkExp : Spec [i64, i64, i64] [i64])
    (S_ver : Spec [i64, i64, i64, i64] [i32]) : Spec [i64, i64, i64] [i32] :=
  fun (rt, wctx, nctx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 then Q (0#32, ()) m
    else ∃ (env tcSt trBuf singH nEnt : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 nctx tcSt ⋆ cell64 (nctx + 32#64) nEnt ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 48#64) singH ⋆ R0) m ∧
      if env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 ∨ singH = 0#64 ∨ nEnt = 0#64 ∨
         (1024#64 : BitVec 64).ult nEnt = true then Q (0#32, ()) m
      else ∃ (idx proofE : BitVec 64) (Rt : Mem 64 → Prop),
        (cell64 trBuf idx ⋆ cell64 (trBuf + 48#64) proofE ⋆ Rt) m ∧
        if ¬ (idx.ult nEnt = true) ∨ proofE = 0#64 then Q (0#32, ()) m
        else lkCps S_isScal (proofE, ()) (fun (sc, ()) m1 =>
          if sc ≠ 0#32 then Q (0#32, ()) m1
          else lkCps S_mkExp (rt, nctx, trBuf, ()) (fun (expTy, ()) m2 =>
            if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m2 fun m3 => Q (0#32, ()) m3
            else lkCps S_ver (rt, wctx, nctx, expTy, ()) Q m2) m1) m

theorem lkSfV2NbCheckProofSpec_mono {S_isScal : Spec [i64] [i32]}
    {S_mkExp : Spec [i64, i64, i64] [i64]} {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hScM : SpecMono S_isScal) (hMeM : SpecMono S_mkExp) (hVrM : SpecMono S_ver) :
    SpecMono (lkSfV2NbCheckProofSpec S_isScal S_mkExp S_ver) := by
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2NbCheckProofSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, tcSt, trBuf, singH, nEnt, R0, hm0, h⟩
  refine ⟨env, tcSt, trBuf, singH, nEnt, R0, hm0, ?_⟩
  by_cases hb : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 ∨ singH = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨idx, proofE, Rt, hmt, h⟩
  refine ⟨idx, proofE, Rt, hmt, ?_⟩
  by_cases hbi : ¬ (idx.ult nEnt = true) ∨ proofE = 0#64
  · rw [ite_eq_left hbi] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hbi] at h ⊢
  refine lkCps_mono hScM h fun ⟨sc, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hsc : sc ≠ 0#32; · rw [ite_eq_left hsc] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right hsc] at h1 ⊢
  refine lkCps_mono hMeM h1 fun ⟨expTy, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h2 ⊢; exact v2Oom_mono h2 fun _ hq => himp _ _ hq
  · rw [ite_eq_right hex] at h2 ⊢; exact lkCps_mono hVrM h2 fun r m3 hq => himp r m3 hq

/-- Complete FrameCalc WP for `lk_sf_v2_nb_check_proof` (`KernelV2`, 4-arg fallback). -/
theorem lk_sf_v2_nb_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isScal : Spec [i64] [i32]} {S_mkExp : Spec [i64, i64, i64] [i64]}
    {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hScM : SpecMono S_isScal) (hMeM : SpecMono S_mkExp) (hVrM : SpecMono S_ver)
    (hSc : Γ.Has "lk_is_scalar" S_isScal)
    (hMkExp : Γ.Has "lk_sf_nb_mk_expected_type" S_mkExp)
    (hVer : Γ.Has "lk_sf_v2_nb_verify_exp_ty" S_ver) :
    ∀ xs m Q X, lkSfV2NbCheckProofSpec S_isScal S_mkExp S_ver xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb_check_proof.body xs m Q X := by
  dsimp [lk_sf_v2_nb_check_proof]; rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_nb_check_proof_body; dsimp only [lkSfV2NbCheckProofSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64
  · rw [ite_eq_left h0] at h
    by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
    by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
    have hn : nctx = 0#64 := (h0.resolve_left hrt).resolve_left hw; subst hn; sym => fsteps
  rw [ite_eq_right h0] at h
  have ⟨hrt0, r1⟩ := not_or.mp h0; have ⟨hw0, hn0⟩ := not_or.mp r1; clear h0 r1
  rcases h with ⟨env, tcSt, trBuf, singH, nEnt, R0, hm0, h⟩
  by_cases hb : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 ∨ singH = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true
  · rw [ite_eq_left hb] at h
    by_cases h1 : env = 0#64; · subst h1; sym => fsteps
    by_cases h2 : tcSt = 0#64; · subst h2; sym => fsteps
    by_cases h3 : trBuf = 0#64; · subst h3; sym => fsteps
    by_cases h4 : singH = 0#64; · subst h4; sym => fsteps
    by_cases h5 : nEnt = 0#64; · subst h5; sym => fsteps
    have h6 : (1024#64 : BitVec 64).ult nEnt = true :=
      ((((hb.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4).resolve_left h5
    sym => fsteps
  rw [ite_eq_right hb] at h
  have ⟨h1, rb1⟩ := not_or.mp hb; have ⟨h2, rb2⟩ := not_or.mp rb1
  have ⟨h3, rb3⟩ := not_or.mp rb2; have ⟨h4, rb4⟩ := not_or.mp rb3
  have ⟨h5, h6⟩ := not_or.mp rb4
  have h6F : (1024#64 : BitVec 64).ult nEnt = false := Bool.eq_false_iff.mpr h6
  clear hb rb1 rb2 rb3 rb4
  rcases h with ⟨idx, proofE, Rt, hmt, h⟩
  by_cases hbi : ¬ (idx.ult nEnt = true) ∨ proofE = 0#64
  · rw [ite_eq_left hbi] at h
    by_cases hi : ¬ (idx.ult nEnt = true)
    · have hiF : idx.ult nEnt = false := Bool.eq_false_iff.mpr hi; sym => fsteps
    · have hiT : idx.ult nEnt = true := Classical.not_not.mp hi
      have hp0 : proofE = 0#64 := hbi.resolve_left hi; subst hp0; sym => fsteps
  rw [ite_eq_right hbi] at h
  have ⟨hiNN, hpNe⟩ := not_or.mp hbi
  have hiT : idx.ult nEnt = true := Classical.not_not.mp hiNN; clear hbi hiNN
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hSc hScM h fun ⟨sc, ⟨⟩⟩ _ h1 => ?_
  clear hm0 hmt hSc hScM; dsimp only at h1 ⊢
  by_cases hsc : sc ≠ 0#32; · rw [ite_eq_left hsc] at h1; sym => fsteps
  rw [ite_eq_right hsc] at h1
  have hsc0 : sc = 0#32 := Classical.not_not.mp hsc; subst hsc0
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hMkExp hMeM h1 fun ⟨expTy, ⟨⟩⟩ _ h2 => ?_
  clear hMkExp hMeM; dsimp only at h2 ⊢
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h2; subst hex
    dsimp only [sfPropOomToWctx] at h2; simp only [↓reduceIte] at h2
    rcases h2 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hex] at h2; sym => fsteps_nogrp; ftactic =>
  exact wpRoInd_call_m hVer hVrM h2 fun _ _ hq => hq

/-- Complete FrameCalc WP for `lk_sf_v2_nb_cb_gates` (`KernelV2`, 4-arg fallback). -/
theorem lk_sf_v2_nb_cb_gates_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    (hStM : SpecMono S_std3) (hPnM : SpecMono S_pin)
    (hCpM : SpecMono S_chkPrf) (hRbM : SpecMono S_runBin)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hChk : Γ.Has "lk_sf_v2_nb_check_proof" S_chkPrf)
    (hRun : Γ.Has "lk_sf_nb_run_bin" S_runBin) :
    ∀ xs m Q X, lkSfNbCbGatesSpec S_std3 S_pin S_chkPrf S_runBin xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb_cb_gates.body xs m Q X := by
  dsimp [lk_sf_v2_nb_cb_gates]; rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X ⟨env, trBuf, proofE, R0, hm0, h⟩
  unfold Func.wpRoInd lk_sf_v2_nb_cb_gates_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hStd3 hStM h fun ⟨stdOk, ⟨⟩⟩ _ h1 => ?_
  clear hm0; dsimp only at h1 ⊢
  by_cases hso : stdOk = 0#32; · rw [ite_eq_left hso] at h1; subst hso; sym => fsteps
  rw [ite_eq_right hso] at h1; rcases h1 with ⟨pins, numPins, R1, hm1, hPn⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ _ h2 => ?_
  clear hm1; dsimp only at h2 ⊢
  by_cases hpo : pinOk = 0#32; · rw [ite_eq_left hpo] at h2; subst hpo; sym => fsteps
  rw [ite_eq_right hpo] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hChk hCpM h2 fun ⟨prfOk, ⟨⟩⟩ _ h3 => ?_; dsimp only at h3 ⊢
  by_cases hco : prfOk = 0#32; · rw [ite_eq_left hco] at h3; subst hco; sym => fsteps
  rw [ite_eq_right hco] at h3; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hRun hRbM h3 fun _ _ hq => hq

/-- Complete all-branch CPS contract for V2 4-arg `lk_sf_v2_native_bin_cb(rt, wctx, e, cb_ctx)`
(enforcing `trig->entry_idx < nctx->num_entries` and `sing_heads[entry_idx] ≠ 0`). -/
@[expose] def lkSfV2NativeBinCbSpec
    (S_recog : Spec [i64, i64, i64, i64] [i32]) (S_gates : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, cbCtx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64 then Q (0#64, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64)
          (Rm : Mem 64 → Prop),
        (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
          mrd fl rsv ⋆ Rm) m ∧
        if tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
           (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
           sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64 then Q (0#64, ()) m
        else lkCps S_recog (e, tbl, nEnt, trBuf, ()) (fun (ok, ()) m1 =>
          if ok = 0#32 then Q (0#64, ()) m1
          else ∃ (nEnt1 singH1 idx shVal : BitVec 64) (Rs1 : Mem 64 → Prop),
            (cell64 (cbCtx + 32#64) nEnt1 ⋆ cell64 (cbCtx + 48#64) singH1 ⋆ cell64 trBuf idx ⋆
             (if idx.ult nEnt1 = true then cell64 (singH1 + idx * 8#64) shVal else emp) ⋆ Rs1) m1 ∧
            if ¬ (idx.ult nEnt1 = true) ∨ shVal = 0#64 then Q (0#64, ()) m1
            else lkCps S_gates (rt, wctx, cbCtx, ()) Q m1) m

theorem lkSfV2NativeBinCbSpec_mono
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates) :
    SpecMono (lkSfV2NativeBinCbSpec S_recog S_gates) := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2NativeBinCbSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, upEnv, R0, hm0, h⟩
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64; · rw [ite_eq_left he] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he] at h ⊢
  rcases h with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv,
    Rm, hmM, h⟩
  refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv, Rm, hmM, ?_⟩
  by_cases hb : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
      sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono hRcM h fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right hok] at h1 ⊢
  rcases h1 with ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, h1b⟩
  refine ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, ?_⟩
  by_cases hsh : ¬ (idx.ult nEnt1 = true) ∨ shVal = 0#64
  · rw [ite_eq_left hsh] at h1b ⊢; exact himp _ _ h1b
  · rw [ite_eq_right hsh] at h1b ⊢; exact lkCps_mono hGtM h1b fun r m2 hq => himp r m2 hq

/-- Complete FrameCalc WP for `lk_sf_v2_native_bin_cb` (`KernelV2`, 4-arg fallback). -/
theorem lk_sf_v2_native_bin_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_sf_nb_recognize_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_nb_cb_gates" S_gates) :
    ∀ xs m Q X, lkSfV2NativeBinCbSpec S_recog S_gates xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body xs m Q X := by
  dsimp [lk_sf_v2_native_bin_cb]; rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_native_bin_cb_body; dsimp only [lkSfV2NativeBinCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h
    by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
    by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
    by_cases hc : cbCtx = 0#64; · subst hc; sym => fsteps
    have he : e = 0#64 := ((h0.resolve_left hrt).resolve_left hw).resolve_left hc
    subst he; sym => fsteps
  rw [ite_eq_right h0] at h
  have ⟨hrt0, r01⟩ := not_or.mp h0; have ⟨hw0, r02⟩ := not_or.mp r01
  have ⟨hc0, he0⟩ := not_or.mp r02; clear h0 r01 r02
  rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
  by_cases henv : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left henv] at hbr
    by_cases hez : env = 0#64
    · subst hez; simp only [↓reduceIte] at hm0; sym => fsteps
    · have hup : upEnv ≠ 0#64 := henv.resolve_left hez
      simp only [hez, ↓reduceIte] at hm0; sym => fsteps
  rw [ite_eq_right henv] at hbr
  have ⟨henv0, hupn⟩ := not_or.mp henv
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hupn; subst hup0
  simp only [henv0, ↓reduceIte] at hm0
  rcases hbr with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv,
    Rm, hmM, hbr2⟩
  unfold lkSfNativeBinCtxMem at hmM
  by_cases hmBad : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
      sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64
  · rw [ite_eq_left hmBad] at hbr2
    clear hRecog hRcM hGates hGtM henv hupn
    sym => fsteps_nogrp
  rw [ite_eq_right hmBad] at hbr2
  have ⟨h1, r1⟩ := not_or.mp hmBad; have ⟨h2, r2⟩ := not_or.mp r1
  have ⟨h3, r3⟩ := not_or.mp r2; have ⟨h4, r4⟩ := not_or.mp r3
  have ⟨h5, r5⟩ := not_or.mp r4; have ⟨h6, r6⟩ := not_or.mp r5
  have ⟨h7, r7⟩ := not_or.mp r6; have ⟨h8, r8⟩ := not_or.mp r7
  have ⟨h9, r9⟩ := not_or.mp r8; have ⟨h10, h11⟩ := not_or.mp r9
  have h6F : (1024#64 : BitVec 64).ult nEnt = false := Bool.eq_false_iff.mpr h6
  clear hmBad r1 r2 r3 r4 r5 r6 r7 r8 r9 henv hupn
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hRecog hRcM hbr2 fun ⟨ok, ⟨⟩⟩ _ h1r => ?_
  clear hm0 hmM hRecog hRcM; dsimp only at h1r ⊢
  by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h1r; subst hok; sym => fsteps
  rw [ite_eq_right hok] at h1r
  rcases h1r with ⟨nEnt1, singH1, idx, shVal, Rs1, hms1, hsh⟩
  by_cases hbad : ¬ (idx.ult nEnt1 = true) ∨ shVal = 0#64
  · rw [ite_eq_left hbad] at hsh
    by_cases hlt : ¬ (idx.ult nEnt1 = true)
    · have hltF : idx.ult nEnt1 = false := Bool.eq_false_iff.mpr hlt
      simp only [hltF, Bool.false_eq_true, ↓reduceIte] at hms1; sym => fsteps
    · have hltT : idx.ult nEnt1 = true := Classical.not_not.mp hlt
      have hsv0 : shVal = 0#64 := hbad.resolve_left hlt; subst hsv0
      simp only [hltT, ↓reduceIte] at hms1; sym => fsteps
  rw [ite_eq_right hbad] at hsh
  have ⟨hltNN, hsvNe⟩ := not_or.mp hbad
  have hltT : idx.ult nEnt1 = true := Classical.not_not.mp hltNN
  simp only [hltT, ↓reduceIte] at hms1
  clear hbad hltNN
  sym => fsteps_nogrp; ftactic =>
  exact wpRoInd_call_m hGates hGtM hsh fun _ _ hq => hq

/-! ## 4. Unconditional Kissat (`[bvSolveVerifiedBin]`) 5-Arg & 4-Arg `DefEq` Soundness -/

/-- **Unconditional Kissat (`bvSolveVerifiedBin`) 5-Arg V2 NativeBin Soundness (`Sort 0..8`):**
reuses `bvSolve_universal_qbe3WpSingleton` + `bvSolve_universal_alignedSlabIndep_uncond` so ANY
5-arg trigger on `[bvSolveVerifiedBin]` accepted by `lk_sf_v2_native_bin5_cb` is provably
definitionally equal to the returned `NatLit rc`! -/
theorem v2Nb5_cb_sound_bvSolve_bounded8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    (hPF : V2Nb5EnvPinnedFaithfulB8 ns C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    {symBs : List UInt8} (hSym : V2SymMatchesBin symBs bvSolveVerifiedBin)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap))
    (hrcMatch : ∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') :
    ∃ (hwpSem : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1 workCap hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
        (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
        (vV2Nb5OutExpr rc) vV2Nb5OutType) ∧
      LkDefEqRel lkenv
        (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
        (lkV2Nb5OutExpr rc) := by
  have _ := bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit
  have ⟨rcSl, hSl⟩ := bvSolve_universal_alignedSlabIndep_uncond b0 b1 workCap hfit
  refine v2Nb5_cb_sound_bounded8 hPF List.mem_cons_self hSym hgate fun hwpSem => ?_
  exact (hrcMatch rcSl hSl).trans (evalNativeBinRc_eq_of_alignedSlabIndep hSl hwpSem).symm

/-- **Compiled 5-Arg `lk_sf_v2_native_bin5_cb` Functional `DefEq` Soundness on
`[bvSolveVerifiedBin]`:**
whenever compiled `lk_sf_v2_native_bin5_cb` runs on `e` (representing `eE`) and returns a non-null
`outE` (`lkV2Nb5OutExpr rc`), both Layer-1A `IsDefEqB (fun k => k ≤ 8)` and `LkDefEqRel lkenv` hold
between `eE` and `outE` (`0` open structures)! -/
theorem lk_sf_v2_native_bin5_cb_defEq_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    (hPF : V2Nb5EnvPinnedFaithfulB8 ns C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    {S_recog : Spec [i64, i64, i64, i64, i64] [i32]} {S_baMk : Spec [i64] [i32]}
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hBaM : SpecMono S_baMk) (hStM : SpecMono S_std3)
    (hPnM : SpecMono S_pin) (hCpM : SpecMono S_chkPrf) (hRbM : SpecMono S_runBin)
    (hRecog : Γ.Has "lk_sf_v2_nb5_recognize" S_recog)
    (hBaMk : Γ.Has "lk_sf_v2_is_ba_mk_name" S_baMk)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hChk : Γ.Has "lk_sf_v2_nb5_check_proof" S_chkPrf)
    (hRun : Γ.Has "lk_sf_v2_nb5_run_bin" S_runBin)
    {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr}
    {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfV2NativeBin5CbSpec S_recog S_baMk S_std3 S_pin S_chkPrf S_runBin xs m
      (fun (r, ()) m' =>
        (r ≠ 0#64 → ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr)
            (rc : UInt64),
          V2SymMatchesBin symBs bvSolveVerifiedBin ∧
          eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
          b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
          lkQbe3ProofGateB8 bud env lkenv true h
            (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
          (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc')) ∧
        ((r ≠ 0#64 → ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr)
            (h' : VExpr) (rc : UInt64),
          eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
          TrExprS env lkenv [] .empty h h' ∧
          (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
            (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
            (vV2Nb5OutExpr rc) vV2Nb5OutType) ∧
          LkDefEqRel lkenv eE (lkV2Nb5OutExpr rc)) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin5_cb.body xs m Q X := by
  refine lk_sf_v2_native_bin5_cb_wp ro Γ Ψ hRcM hBaM hStM hPnM hCpM hRbM
    hRecog hBaMk hStd3 hPin hChk hRun xs m Q X ?_
  refine lkSfV2NativeBin5CbSpec_mono hRcM hBaM hStM hPnM hCpM hRbM _ _ _ _ _ _ hSpec ?_
  rintro ⟨r, ⟨⟩⟩ m' ⟨hHit, hQ⟩
  refine hQ fun hr => ?_
  obtain ⟨symBs, b0, b1, workCap, h, rc, hSym, heE, hfit, hgate, hrcMatch⟩ := hHit hr
  obtain ⟨_, h', _, htrH, hVDef, hLkDef⟩ :=
    v2Nb5_cb_sound_bvSolve_bounded8 hPF hSym hfit hgate hrcMatch
  exact ⟨symBs, b0, b1, workCap, h, h', rc, heE, htrH, hVDef, heE ▸ hLkDef⟩

/-- **Compiled 4-Arg Fallback `lk_sf_v2_native_bin_cb` Functional `DefEq` Soundness on
`[bvSolveVerifiedBin]`:**
whenever compiled 4-arg `lk_sf_v2_native_bin_cb` runs on `e` (representing `eE`) and returns a
non-null `outE` (`C.lkUInt64 rc`, i.e., `UInt64.ofNat rc`), both Layer-1A
`IsDefEqB (fun k => k ≤ 8)` and `LkDefEqRel lkenv` hold between `eE` and `C.lkUInt64 rc`! -/
theorem lk_sf_v2_native_bin_cb_defEq_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bud : VBudget} {env : SpecVEnv} {lkenv : LkEnv}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C [bvSolveVerifiedBin] (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C [bvSolveVerifiedBin] bud env)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_sf_nb_recognize_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_nb_cb_gates" S_gates)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {eE : LkExpr}
    {Q : Post [i64]} {X : XPost}
    (hSpec : lkSfV2NativeBinCbSpec S_recog S_gates xs m
      (fun (r, ()) m' =>
        (r ≠ 0#64 → ∃ (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
          eE = lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h ∧
          b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
          lkQbe3ProofGateB8 bud env lkenv true h
            (lkMkNbExpectedSingletonType ns C bvSolveVerifiedBin b0 b1 workCap) ∧
          (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
          (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0)) ∧
        ((r ≠ 0#64 → ∃ (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (h' : VExpr) (rc : UInt64),
          eE = lkMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h ∧
          TrExprS env lkenv [] .empty h h' ∧
          (∀ U v, IsDefEqB (fun k => k ≤ 8) bud env U v []
            (vMkEvalNativeBinRcApp C bvSolveVerifiedBin b0 b1 workCap h')
            (C.vUInt64 rc) C.vUInt64Type) ∧
          LkDefEqRel lkenv eE (C.lkUInt64 rc)) → Q (r, ()) m')) X) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body xs m Q X := by
  refine lk_sf_v2_native_bin_cb_wp ro Γ Ψ hRcM hGtM hRecog hGates xs m Q X ?_
  refine lkSfV2NativeBinCbSpec_mono hRcM hGtM _ _ _ _ _ _ hSpec ?_
  rintro ⟨r, ⟨⟩⟩ m' ⟨hHit, hQ⟩
  refine hQ fun hr => ?_
  obtain ⟨b0, b1, workCap, h, rc, heE, hfit, hgate, hrcMatch, hhWf⟩ := hHit hr
  have ⟨rcSl, hSl⟩ := bvSolve_universal_alignedSlabIndep_uncond b0 b1 workCap hfit
  obtain ⟨_, h', _, htrH, hVDef, hLkDef, _⟩ :=
    lk_sf_native_bin_cb_sound_bounded8 hwf hpin hfaith List.mem_cons_self hgate
      (fun hwpSem =>
        (hrcMatch rcSl hSl).trans (evalNativeBinRc_eq_of_alignedSlabIndep hSl hwpSem).symm)
      hhWf
  exact ⟨b0, b1, workCap, h, h', rc, heE, htrH, hVDef, heE ▸ hLkDef⟩

end

#assert_std3 lkSfV2Nb5CheckProofSpec
#assert_std3 lkSfV2Nb5CheckProofSpec_mono
#assert_std3 lk_sf_v2_nb5_check_proof_wp
#assert_std3 lkSfV2Nb5RunBinSpec
#assert_std3 lkSfV2Nb5RunBinSpec_mono
#assert_std3 lk_sf_v2_nb5_run_bin_wp
#assert_std3 lkSfV2Nb5PinScanLoopSpec
#assert_std3 lkSfV2NativeBin5CbSpec
#assert_std3 lkSfV2NativeBin5CbSpec_mono
#assert_std3 lk_sf_v2_native_bin5_cb_wp
#assert_std3 lkSfV2NbCheckProofSpec
#assert_std3 lkSfV2NbCheckProofSpec_mono
#assert_std3 lk_sf_v2_nb_check_proof_wp
#assert_std3 lk_sf_v2_nb_cb_gates_wp
#assert_std3 lkSfV2NativeBinCbSpec
#assert_std3 lkSfV2NativeBinCbSpec_mono
#assert_std3 lk_sf_v2_native_bin_cb_wp
#assert_std3 v2Nb5_cb_sound_bvSolve_bounded8
#assert_std3 lk_sf_v2_native_bin5_cb_defEq_sound
#assert_std3 lk_sf_v2_native_bin_cb_defEq_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5
