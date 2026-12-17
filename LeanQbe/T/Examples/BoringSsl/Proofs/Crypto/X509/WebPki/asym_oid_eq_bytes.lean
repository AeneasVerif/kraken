/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_oid_eq_bytes`

Proves `asym_oid_eq_bytes_wp` against `asymOidEqBytesSpec ro` (constant-time OID byte comparison
via `bssl_ct_memeq`, supporting RAM & `.rodata` OID tables).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `asym_oid_eq_bytes` (parametric over `bssl_ct_memeq`). -/
public theorem asym_oid_eq_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, asymOidEqBytesSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_oid_eq_bytes_body a m Q X := by
  rintro ⟨oidPtr, wantPtr, wantLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_oid_eq_bytes_body
  dsimp only [asymOidEqBytesSpec] at hspec
  by_cases hp0 : oidPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  rw [ite_eq_right hp0] at hspec
  obtain ⟨cbs, R, hmCbs, hBody⟩ := hspec
  have hLdData : loadVal (roLoadMem ro.mem m) i64 oidPtr = some cbs.data := load_cbs_data_ro hmCbs
  have hLdLen : loadVal (roLoadMem ro.mem m) i64 (oidPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro hmCbs
  refine ⟨cbs.len, hLdLen, ?_⟩
  by_cases hlen : cbs.len ≠ wantLen
  · rw [ite_eq_left hlen] at hBody
    have hNe : (cbs.len != wantLen) = true := bne_iff_ne.mpr hlen
    exact ⟨fun _ => hBody, fun hf => absurd (hNe.symm.trans hf) (by decide)⟩
  · have hlenEq : cbs.len = wantLen := Classical.not_not.mp hlen
    rw [ite_eq_right hlen] at hBody
    obtain ⟨oidBs, wantBs, hoidL, hwantL, hoidM, hwantM, hQ⟩ := hBody
    have hEqF : (cbs.len != wantLen) = false := by rw [hlenEq]; simp
    refine ⟨fun ht => absurd (hEqF.symm.trans ht) (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group
      (fun r mj => mj = m ∧ r.1 = if oidBs = wantBs then 1#32 else 0#32)
      (fun _ ⟨rc, ⟨⟩⟩ mj ⟨hmj, hrc⟩ => by subst mj; subst hrc; exact hQ) fun J hJ => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
    refine ⟨cbs.data, hLdData, ?_⟩
    refine ⟨fun r m' => r.1 = (if oidBs = wantBs then 1#64 else 0#64) ∧ m' = m, X,
      hMemeq (cbs.data, wantPtr, wantLen, ()) m _ X
        ⟨oidBs, wantBs, hoidL, hwantL, hoidM, hwantM, rfl, rfl⟩,
      ?_, fun _ _ _ _ h => h⟩
    rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, hm'⟩; subst m'; subst hr
    by_cases heq : oidBs = wantBs
    · simp only [heq, ↓reduceIte]
      exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, by simp [heq]⟩, fun hf => absurd hf (by decide)⟩
    · simp only [heq, ↓reduceIte]
      exact ⟨fun ht => absurd ht (by decide), fun _ => hJ (0#32, ()) m ⟨rfl, by simp [heq]⟩⟩

#assert_std3 asym_oid_eq_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
