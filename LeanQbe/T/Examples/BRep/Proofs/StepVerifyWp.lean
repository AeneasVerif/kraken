/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepVerify
public import LeanQbe.T.Examples.BRep.Spec.StepVerify
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyMath
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyFieldsWp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyPass1Wp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyLoopWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 WP Proofs — Tier D Shells, Roots, Validator & SegCert (`StepVerifyWp.lean`)

Verifies functions `28`–`31` of `BRep/Src/StepVerify.lean` and seals `brepStepVerifySegCert`
(`<= std3`, `0` `sorry`, `100%` `#assert_std3`, FrameCalc V2.10 — zero `maxHeartbeats`):
* `brep_stepv_check_shell_wp` (`28`: 2-pass AIC 511 + exact 2-manifold degree-2 pairing)
* `brep_stepv_check_bwv_voids_wp` (`29`: AIC 514 `WR5` `.F.` void shell check)
* `brep_stepv_check_roots_wp` (`30`: AIC 514 `WR1–WR6` + `SDR -> ABSR` roots)
* `brep_step_verify_bytes_wp` (`31`: top-level fail-closed `.step`-on-disk validator)
* `brepStepVerifySegCert`: all `31` functions sealed against `brepStepVerifySpecs`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepVerify
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Proofs.StepVerifyKit (bv64_add1_c bv64_maxLen_lt_c bv64_maxSlots_lt_f
  raw_getD_eq_of_load slotKind_of_mod64 wp_peel_fwd1_c)

private theorem slotKind_of_sw64_w {ws : List (BitVec 32)} {idx k : Nat}
    (h : BitVec.setWidth 64 (ws.getD (8 * idx) 0#32) = BitVec.ofNat 64 k) (hk : k < 2 ^ 64) :
    slotKind ws idx = k := by
  have hn := congrArg BitVec.toNat h
  rw [bv32_zext64_toNat_sv, bv64_ofNat_toNat_sv hk] at hn; exact hn

private theorem slotKind_of_mod64_nested_w {ws : List (BitVec 32)} {x : BitVec 32} {f k : Nat}
    (h : ws.getD (8 * ((ws.getD (8 * (x.toNat % 2 ^ 64) + f) 0#32).toNat % 2 ^ 64)) 0#32 =
      BitVec.ofNat 32 k) (hk : k < 2 ^ 32) :
    slotKind ws (ws.getD (8 * x.toNat + f) 0#32).toNat = k := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))] at h
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (ws.getD (8 * x.toNat + f) 0#32).isLt (by decide))] at h
  unfold slotKind; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem sv_lt_pow64_of_le_len {a n : Nat}
    (ha : a ≤ n) (hMax : n ≤ stepVMaxLen) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans ha hMax)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bv64_maxLen_lt_c)

private theorem sv_succ_lt_pow64_of_le_len {a n : Nat}
    (ha : a ≤ n) (hMax : n ≤ stepVMaxLen) : a + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans ha hMax) 1)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) bv64_maxLen_lt_c)

private theorem sv_lt_pow64_of_le_ms {a ms : Nat}
    (ha : a ≤ ms) (hMsMax : ms ≤ stepVMaxSlots) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans ha hMsMax)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bv64_maxSlots_lt_f)

private theorem sv_ne_err_of_le_len {p : BitVec 64} {n : Nat}
    (hp : p.toNat ≤ n) (hMax : n ≤ stepVMaxLen) : p ≠ stepVErr := by
  intro hE; subst hE
  exact absurd (Nat.le_trans hp hMax) (by decide)

private theorem sv_lt_of_le_succ_ne {j id : Nat} (hj : j < id + 1) (hne : j ≠ id) : j < id :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne

/-! ## 1. Reusable Call Combinators (`28`–`30`) -/

public theorem wp_call_stepv_check_shell {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr csBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_check_shell" brepStepvCheckShellSpec)
    (hCs : csBv.toNat < ms) (hWf : StepVSlotsWf raw.length ms ws)
    (hMemo : StepVShellMemoOk raw ms ws)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → StepVSlotsSameCore ms ws ws' → StepVShellMemoOk raw ms ws' →
      (r = 1#64 → StepVShellOk raw ms ws' csBv.toNat) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_stepv_check_shell"
      (Arg.var descPtr, Arg.var csBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ err' ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧
      StepVSlotsSameCore ms ws ws' ∧ StepVShellMemoOk raw ms ws' ∧
      (res.1 = 1#64 → StepVShellOk raw ms ws' csBv.toNat) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hCs, hWf, hMemo, hm, ?_⟩
    intro r err' ws' m' hr hsc hm' hok hm1; exact ⟨err', ws', hr, hsc, hm', hok, hm1⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨err', ws', hr, hsc, hm', hok, hm1⟩; exact hk r err' ws' m' hr hsc hm' hok hm1

public theorem wp_call_stepv_check_bwv_voids {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr bwvBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_check_bwv_voids" brepStepvCheckBwvVoidsSpec)
    (hBwv : bwvBv.toNat < ms) (hKind : slotKind ws bwvBv.toNat = stepKBwv)
    (hWf : StepVSlotsWf raw.length ms ws) (hMemo : StepVShellMemoOk raw ms ws)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → StepVSlotsSameCore ms ws ws' → StepVShellMemoOk raw ms ws' →
      (r = 1#64 → StepVBwvVoidsOk raw ms ws' bwvBv.toNat) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_stepv_check_bwv_voids"
      (Arg.var descPtr, Arg.var bwvBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ err' ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧
      StepVSlotsSameCore ms ws ws' ∧ StepVShellMemoOk raw ms ws' ∧
      (res.1 = 1#64 → StepVBwvVoidsOk raw ms ws' bwvBv.toNat) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hBwv, hKind, hWf, hMemo, hm, ?_⟩
    intro r err' ws' m' hr hsc hm' hok hm1; exact ⟨err', ws', hr, hsc, hm', hok, hm1⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨err', ws', hr, hsc, hm', hok, hm1⟩; exact hk r err' ws' m' hr hsc hm' hok hm1

public theorem wp_call_stepv_check_roots {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_check_roots" brepStepvCheckRootsSpec)
    (hMs2 : 2 ≤ ms) (hWf : StepVSlotsWf raw.length ms ws) (hMemo : StepVShellMemoOk raw ms ws)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → StepVSlotsSameCore ms ws ws' →
      (r = 1#64 → StepVRootsOk raw ms ws') →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "brep_stepv_check_roots"
      (Arg.var descPtr, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ err' ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧
      StepVSlotsSameCore ms ws ws' ∧ (res.1 = 1#64 → StepVRootsOk raw ms ws') ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hMs2, hWf, hMemo, hm, ?_⟩
    intro r err' ws' m' hr hsc hok hm'; exact ⟨err', ws', hr, hsc, hok, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨err', ws', hr, hsc, hok, hm'⟩; exact hk r err' ws' m' hr hsc hok hm'

/-! ## 2. Functions `28`–`29` (`check_shell`, `check_bwv_voids`) -/

/-- 28. `brep_stepv_check_shell_wp`: 2-pass AIC 511 + exact 2-manifold pairing + memoization! -/
public theorem brep_stepv_check_shell_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hFace : Γ.Has "brep_stepv_check_face" brepStepvCheckFaceSpec) :
    ∀ xs m Q X, brepStepvCheckShellSpec xs m Q X →
      Func.wp Γ brep_stepv_check_shell.body xs m Q X := by
  dsimp [brep_stepv_check_shell]
  rintro ⟨descPtr, csBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hCs, hWf, hMemo, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length :=
    bv64_ofNat_toNat_sv (sv_lt_pow64_of_le_len (Nat.le_refl _) hMax)
  have hMsEq : (BitVec.ofNat 64 ms).toNat = ms :=
    bv64_ofNat_toNat_sv (sv_lt_pow64_of_le_ms (Nat.le_refl _) hMsMax)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  dsimp only [Func.wp, brep_stepv_check_shell_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_slot0 hm hCs
  sym =>
    fsteps_nogrp
    · ftactic =>
      apply wp_store_err_imm hm; intro hmE
      sym => fsteps_nogrp; ftactic =>
        exact hQ 0#64 _ ws _ (Or.inl rfl) (sameCore_refl hWsLen) hMemo (fun h => by cases h) hmE
    · ftactic =>
      have hCsK : slotKind ws csBv.toNat = stepKCs := by
        have h : ws.getD (8 * csBv.toNat) 0#32 = (7 : BitVec 32) := by assumption
        unfold slotKind; rw [h]; rfl
      have hCsA2 : slotA2 ws csBv.toNat + 1 ≤ raw.length :=
        (hWf.2 csBv.toNat hCs (by rw [hCsK]; decide)).2.2.2.2.2.1 (Or.inr (Or.inl hCsK))
      apply wp_load_slot (f := 7) hm hCs (by decide)
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hAux1 : slotAux1 ws csBv.toNat = 1 := by
            have h : ws.getD (8 * csBv.toNat + 7) 0#32 = (1 : BitVec 32) := by assumption
            unfold slotAux1; rw [h]; rfl
          exact hQ 1#64 errCode ws _ (Or.inr rfl) (sameCore_refl hWsLen) hMemo
            (fun _ => hMemo csBv.toNat hCs hCsK hAux1) hm
        · ftactic =>
          floop_inv
            (inv := fun (pass, ()) ml =>
              pass.toNat ≤ 2 ∧
              ∃ err1 ws1,
                (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err1 ws1 ⋆ R) ml ∧
                StepVSlotsSameCore ms ws ws1 ∧ StepVShellMemoOk raw ms ws1 ∧
                (pass.toNat ≥ 1 → ∃ afs0 : List Nat,
                  stepVReadRefList raw ms (slotA2 ws csBv.toNat + 1) = some afs0 ∧
                  afs0.length ≥ 1 ∧ ∀ af ∈ afs0, StepVFaceOk ms ws1 af) ∧
                (pass.toNat ≥ 2 → ∃ afs1 : List Nat,
                  stepVReadRefList raw ms (slotA2 ws csBv.toNat + 1) = some afs1 ∧
                  afs1.length ≥ 1 ∧ ∀ af ∈ afs1, StepVFacePaired ms ws1 af csBv.toNat))
            (μ := fun (pass, ()) => 2 - pass.toNat)
          · fjump
            exact ⟨Nat.zero_le _, ⟨errCode, ws, hm, sameCore_refl hWsLen, hMemo,
              fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
          · rename_i hM hPassLe err1 ws1 hm1 hSc1 hMemo1 hAfs0 hAfs1
            have hWf1 := sameCore_preserves_slotsWf hSc1 hWf
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hPassLt : pass.toNat < 2 := by assumption
                apply wp_load_slot (f := 5) hm1 hCs (by decide); sym => fsteps_nogrp; ftactic =>
                have hA2Eq : (BitVec.setWidth 64 (ws1.getD (8 * csBv.toNat + 5) 0#32)).toNat =
                    slotA2 ws1 csBv.toNat := bv32_zext64_toNat_sv _
                have hA2Same : slotA2 ws1 csBv.toNat = slotA2 ws csBv.toNat :=
                  (hSc1.2.2 csBv.toNat hCs).2.2.2.2.2.symm
                have hP0 := bv64_add1_c
                  (x := BitVec.setWidth 64 (ws1.getD (8 * csBv.toNat + 5) 0#32))
                  (by rw [hA2Eq, hA2Same]; exact sv_lt_pow64_of_le_len hCsA2 hMax)
                floop_inv
                  (inv := fun (p, cnt, dn, ()) mlp =>
                    p.toNat ≤ raw.length ∧ cnt.toNat ≤ p.toNat ∧ (dn = 0 ∨ dn = 1) ∧
                    ∃ (err2 : Nat) (ws2 : List (BitVec 32)) (afs : List Nat),
                      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err2 ws2 ⋆ R) mlp ∧
                      StepVSlotsSameCore ms ws ws2 ∧ StepVShellMemoOk raw ms ws2 ∧
                      (pass ≠ 0#64 → ws2 = ws1) ∧ afs.length = cnt.toNat ∧
                      (dn = 0 → ∀ rest : List Nat, stepVReadRefList raw ms p.toNat = some rest →
                        stepVReadRefList raw ms (slotA2 ws csBv.toNat + 1) = some (afs ++ rest)) ∧
                      (dn = 1 → stepVReadRefList raw ms (slotA2 ws csBv.toNat + 1) = some afs) ∧
                      (pass = 0#64 → ∀ af ∈ afs, StepVFaceOk ms ws2 af) ∧
                      (pass ≠ 0#64 → ∀ af ∈ afs, StepVFacePaired ms ws2 af csBv.toNat))
                  (μ := fun (p, _, dn, ()) =>
                    (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
                · fjump
                  exact ⟨by rw [hP0, hA2Eq, hA2Same]; exact hCsA2, Nat.zero_le _, Or.inl rfl,
                    ⟨err1, ws1, [], hm1, hSc1, hMemo1, fun _ => rfl, rfl,
                     fun _ rest h => by rw [hP0, hA2Eq, hA2Same] at h; simpa using h,
                     fun h => absurd h (by decide),
                     fun _ _ h => absurd h List.not_mem_nil,
                     fun _ _ h => absurd h List.not_mem_nil⟩⟩
                · rename_i hMp hpLe hCntLe hDn err2 ws2 afs hm2 hSc2 hMemo2 hPm2 hAfLen
                    hRdCont hRdDone hP0S hP1S
                  have hWf2 := sameCore_preserves_slotsWf hSc2 hWf
                  obtain ⟨RBuf2, hBufR2⟩ := stepv_state_as_buf hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hdn0 : dn = 0 := by assumption
                      apply wp_load_desc_buf hm2; sym => fsteps_nogrp; ftactic =>
                      apply wp_load_desc_len hm2; sym => fsteps_nogrp; ftactic =>
                      apply wp_load_desc_ms hm2; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_stepv_parse_ref_det (posBv := p) hRef hLenEq (Or.inr hpLe)
                        hMsLe hBufR2; intro rf hRfDet hrf
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          apply wp_store_err_imm hm2; intro hmE
                          sym => fsteps_nogrp; ftactic =>
                            exact hQ 0#64 _ ws2 _ (Or.inl rfl) hSc2 hMemo2
                              (fun h => by cases h) hmE
                        · ftactic =>
                          have hRfNe : rf ≠ 0#64 := by assumption
                          rcases hrf with h0 | ⟨hGtR, hLeR, _, hAfLt⟩
                          · exact absurd h0 hRfNe
                          · rw [hMsEq] at hAfLt
                            have hPNeErr : p ≠ stepVErr := sv_ne_err_of_le_len hpLe hMax
                            have hRfFn : stepVParseRefFn raw ms p.toNat = rf := by
                              have h := hRfDet hPNeErr; rw [hMsEq] at h; exact h.symm
                            apply wp_call_stepv_check_face hFace hAfLt hCs hWf2 hm2
                            intro rfc err3 ws3 m3 hrfc hSc23 hCs23 hPm23 hF0 hF1 hm3
                            have hMemo3 : StepVShellMemoOk raw ms ws3 :=
                              stepVShellMemoOk_of_cs_aux1_eq hSc23 hCs23 hMemo2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                exact hQ 0#64 err3 ws3 m3 (Or.inl rfl)
                                  (sameCore_trans hSc2 hSc23) hMemo3 (fun h => by cases h) hm3
                              · ftactic =>
                                have hr1 : rfc = 1#64 := hrfc.resolve_left (by assumption)
                                have hSc3 := sameCore_trans hSc2 hSc23
                                have hPm3 : pass ≠ 0#64 → ws3 = ws1 :=
                                  fun h => (hPm23 h).trans (hPm2 h)
                                obtain ⟨RBuf3, hBufR3⟩ := stepv_state_as_buf hm3
                                apply wp_load_desc_buf hm3; sym => fsteps_nogrp; ftactic =>
                                apply wp_load_desc_len hm3; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_stepv_skip_ws_det (posBv := rf >>> 32#64) hSkipWs
                                  hLenEq (Or.inr hLeR) hBufR3; intro p2 hP2Det hp2
                                apply wp_join_group (ts := [])
                                  (P := fun () mle =>
                                    (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err3
                                      ws3 ⋆ R) mle)
                                · intro _ _ mle hmle; try dsimp only [Blocks.get]
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_store_err_imm hmle; intro hmE
                                  exact hQ 0#64 _ ws3 _ (Or.inl rfl) hSc3 hMemo3
                                    (fun h => by cases h) hmE
                                · intro _ _
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hm3
                                    · ftactic =>
                                      apply wp_load_desc_len hm3
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hm3
                                        · ftactic =>
                                          have hP2Ne : p2 ≠ stepVErr := by assumption
                                          rcases hp2 with hE | ⟨hGe2, hLe2, _⟩
                                          · exact absurd hE hP2Ne
                                          · have hp2Lt : p2.toNat < raw.length := by
                                              rw [← hLenEq]; exact Nat.lt_of_not_le (by assumption)
                                            have hP2Fn : stepVSkipWsFn raw (rf >>> 32#64).toNat =
                                                p2 := by
                                              have hShNe : (rf >>> 32#64) ≠ stepVErr :=
                                                sv_ne_err_of_le_len hLeR hMax
                                              exact (hP2Det hShNe).symm
                                            have hcnt1 := bv64_add1_c (x := cnt)
                                              (sv_succ_lt_pow64_of_le_len
                                                (Nat.le_trans hCntLe hpLe) hMax)
                                            have hAfsOk0 : pass = 0#64 →
                                                ∀ af ∈ afs ++ [(rf &&& 0xFFFFFFFF#64).toNat],
                                                  StepVFaceOk ms ws3 af := by
                                              intro h0 af haf
                                              simp only [List.mem_append,
                                                List.mem_singleton] at haf
                                              rcases haf with hm | rfl
                                              · exact sameCore_preserves_faceOk hSc23
                                                  (hP0S h0 af hm)
                                              · exact hF0 hr1 h0
                                            have hAfsOk1 : pass ≠ 0#64 →
                                                ∀ af ∈ afs ++ [(rf &&& 0xFFFFFFFF#64).toNat],
                                                  StepVFacePaired ms ws3 af csBv.toNat := by
                                              intro hnz af haf
                                              have hEqW : ws3 = ws2 := hPm23 hnz
                                              simp only [List.mem_append,
                                                List.mem_singleton] at haf
                                              rcases haf with hm | rfl
                                              · rw [hEqW]; exact hP1S hnz af hm
                                              · exact hF1 hr1 hnz
                                            let afId := (rf &&& 0xFFFFFFFF#64).toNat
                                            apply wp_join_group (ts := [i64, i64])
                                              (P := fun (p', dn', ()) mlb =>
                                                (raw.length - p'.toNat) * 2 +
                                                  (if dn' = 0 then 1 else 0) <
                                                (raw.length - p.toNat) * 2 +
                                                  (if dn = 0 then 1 else 0) ∧
                                                mlb = m3 ∧ p'.toNat ≤ raw.length ∧
                                                (cnt + 1).toNat ≤ p'.toNat ∧
                                                (dn' = 0 ∨ dn' = 1) ∧
                                                (dn' = 0 → ∀ rest : List Nat,
                                                  stepVReadRefList raw ms p'.toNat = some rest →
                                                  stepVReadRefList raw ms
                                                    (slotA2 ws csBv.toNat + 1) =
                                                    some ((afs ++ [afId]) ++ rest)) ∧
                                                (dn' = 1 →
                                                  stepVReadRefList raw ms
                                                    (slotA2 ws csBv.toNat + 1) =
                                                    some (afs ++ [afId])))
                                            · rintro _ ⟨p', dn', ⟨⟩⟩ mlb
                                                ⟨hDec, hmlb, hp'L, hc'L, hdn', hRC', hRD'⟩
                                              rw [hmlb]; try dsimp only [Blocks.get]
                                              exact hMp (p', cnt + 1, dn', ()) m3 hDec
                                                ⟨hp'L, hc'L, hdn',
                                                 ⟨err3, ws3, afs ++ [afId], hm3, hSc3, hMemo3,
                                                  hPm3, by simp [hAfLen]; exact hcnt1.symm,
                                                  hRC', hRD', hAfsOk0, hAfsOk1⟩⟩
                                            · intro _ _
                                              sym => fsteps_nogrp; ftactic =>
                                              apply wp_load_desc_buf hm3
                                              sym => fsteps_nogrp; ftactic =>
                                              apply wp_load8_buf (stepv_state_buf hm3) hp2Lt
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                  have h1 := bv64_add1_c (x := p2)
                                                    (sv_lt_pow64_of_le_len
                                                      (Nat.succ_le_of_lt hp2Lt) hMax)
                                                  have hComma : raw.getD p2.toNat 0 = 44 :=
                                                    raw_getD_eq_of_load hp2Lt (v := 44)
                                                      (by decide) (by assumption)
                                                  have hpLtP2 : p.toNat < p2.toNat :=
                                                    Nat.lt_of_lt_of_le hGtR hGe2
                                                  have hp21Le : (p2 + 1).toNat ≤ raw.length :=
                                                    h1 ▸ Nat.succ_le_of_lt hp2Lt
                                                  have hCntP1 : (cnt + 1).toNat ≤ (p2 + 1).toNat :=
                                                    hcnt1 ▸ h1 ▸ Nat.add_le_add_right
                                                      (Nat.le_trans hCntLe (Nat.le_of_lt hpLtP2)) 1
                                                  refine ⟨bv64_meas_step
                                                    (h1 ▸ Nat.lt_succ_of_lt hpLtP2) hp21Le,
                                                    rfl, hp21Le, hCntP1,
                                                    hDn, fun _ rest hR =>
                                                      ?_, fun h => absurd (hdn0.symm.trans h)
                                                        (by decide)⟩
                                                  rw [h1] at hR
                                                  have hStep := stepVReadRefList_step_comma
                                                    hMax hMsMax hpLe hRfFn hRfNe hP2Fn hP2Ne
                                                    hp2Lt hComma hR
                                                  simpa [List.append_assoc] using
                                                    hRdCont hdn0 (afId :: rest) hStep
                                                · ftactic =>
                                                  apply wp_load_desc_buf hm3
                                                  sym => fsteps_nogrp; ftactic =>
                                                  apply wp_load8_buf (stepv_state_buf hm3)
                                                    hp2Lt
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                      have hClose : raw.getD p2.toNat 0 = 41 :=
                                                        raw_getD_eq_of_load hp2Lt (v := 41)
                                                          (by decide) (by assumption)
                                                      have hpLtP2 : p.toNat < p2.toNat :=
                                                        Nat.lt_of_lt_of_le hGtR hGe2
                                                      refine ⟨by
                                                        rw [hdn0]
                                                        exact bv64_meas_done (Nat.le_of_lt hpLtP2)
                                                          hLe2,
                                                        rfl, hLe2,
                                                        hcnt1 ▸ Nat.succ_le_of_lt
                                                          (Nat.lt_of_le_of_lt hCntLe hpLtP2),
                                                        Or.inr rfl,
                                                        fun h => absurd h (by decide), fun _ => ?_⟩
                                                      have hStep := stepVReadRefList_step_close
                                                        hRfFn hRfNe hP2Fn hP2Ne hp2Lt hClose
                                                      exact hRdCont hdn0 [afId] hStep
                                                    · ftactic =>
                                                      apply wp_store_err_imm hm3
                                                      intro hmE
                                                      exact hQ 0#64 _ ws3 _
                                                        (Or.inl rfl) hSc3 hMemo3
                                                        (fun h => by cases h) hmE
                    · ftactic =>
                      apply wp_store_err_imm hm2; intro hmE
                      exact hQ 0#64 _ ws2 _ (Or.inl rfl) hSc2 hMemo2 (fun h => by cases h) hmE
                    · ftactic =>
                      have hp1 := bv64_add1_c (x := pass)
                        (Nat.lt_trans (Nat.add_lt_add_right hPassLt 1) (by decide))
                      change 2 - (pass + 1).toNat < 2 - pass.toNat
                      rw [hp1]
                      exact Nat.sub_lt_sub_left hPassLt (Nat.lt_succ_self _)
                    · ftactic =>
                      have hp1 := bv64_add1_c (x := pass)
                        (Nat.lt_trans (Nat.add_lt_add_right hPassLt 1) (by decide))
                      have hdn1 : dn = 1 := hDn.resolve_left (by assumption)
                      have hRd := hRdDone hdn1
                      have hCntPos : afs.length ≥ 1 := by
                        have hne : cnt ≠ 0 := by assumption
                        rw [hAfLen]
                        exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
                      refine ⟨hp1 ▸ Nat.succ_le_of_lt hPassLt,
                        ⟨err2, ws2, hm2, hSc2, hMemo2, fun _ => ?_, fun h2 => ?_⟩⟩
                      · by_cases h0 : pass = 0#64
                        · exact ⟨afs, hRd, hCntPos, hP0S h0⟩
                        · rw [hPm2 h0]
                          exact hAfs0 (Nat.pos_of_ne_zero fun hz =>
                            h0 (BitVec.eq_of_toNat_eq hz))
                      · have hnz : pass ≠ 0#64 := fun h0 => by
                          rw [h0] at h2; exact absurd h2 (by decide)
                        exact ⟨afs, hRd, hCntPos, hP1S hnz⟩
              · ftactic =>
                have hPass2 : pass.toNat = 2 :=
                  Nat.le_antisymm hPassLe (Nat.le_of_not_lt (by assumption))
                rcases hAfs0 (hPass2 ▸ (by decide)) with ⟨afs0, hRd0, hLen0, hOk0⟩
                rcases hAfs1 (hPass2 ▸ Nat.le_refl 2) with ⟨afs1, hRd1, _, hOk1⟩
                have hAfsEq : afs0 = afs1 := Option.some.inj (hRd0.symm.trans hRd1)
                subst hAfsEq
                have hSh1 : StepVShellOk raw ms ws1 csBv.toNat :=
                  ⟨hCs, (hSc1.2.2 csBv.toNat hCs).1.symm.trans hCsK, afs0, ws1,
                    by rw [← (hSc1.2.2 csBv.toNat hCs).2.2.2.2.2]; exact hRd0,
                    hLen0, hOk0, sameCore_refl hSc1.2.1, hOk1⟩
                sym => fsteps_nogrp; ftactic =>
                apply wp_store_slot_imm (f := 7) hm1 hCs (by decide); intro hmS
                have hScS1 := sameCore_of_set_aux (id := csBv.toNat) (f := 7) (v := 1#32)
                  hSc1.2.1 (Or.inr rfl)
                exact hQ 1#64 err1 _ _ (Or.inr rfl) (sameCore_trans hSc1 hScS1)
                  (stepVShellMemoOk_set_cs hSc1.2.1 hCs hMemo1 hSh1)
                  (fun _ => sameCore_preserves_shellOk hScS1 hSh1) hmS

/-- 29. `brep_stepv_check_bwv_voids_wp`: enforces ISO 10303-514 AIC 514 `WR5` (`.F.`!). -/
public theorem brep_stepv_check_bwv_voids_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hShell : Γ.Has "brep_stepv_check_shell" brepStepvCheckShellSpec) :
    ∀ xs m Q X, brepStepvCheckBwvVoidsSpec xs m Q X →
      Func.wp Γ brep_stepv_check_bwv_voids.body xs m Q X := by
  dsimp [brep_stepv_check_bwv_voids]
  rintro ⟨descPtr, bwvBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hBwv, hBwvK, hWf, hMemo, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length :=
    bv64_ofNat_toNat_sv (sv_lt_pow64_of_le_len (Nat.le_refl _) hMax)
  have hMsEq : (BitVec.ofNat 64 ms).toNat = ms :=
    bv64_ofNat_toNat_sv (sv_lt_pow64_of_le_ms (Nat.le_refl _) hMsMax)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  have hBwvA2 : slotA2 ws bwvBv.toNat + 1 ≤ raw.length :=
    (hWf.2 bwvBv.toNat hBwv (by rw [hBwvK]; decide)).2.2.2.2.2.1 (Or.inl hBwvK)
  dsimp only [Func.wp, brep_stepv_check_bwv_voids_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_slot (f := 5) hm hBwv (by decide); sym => fsteps_nogrp; ftactic =>
  have hA2Eq : (BitVec.setWidth 64 (ws.getD (8 * bwvBv.toNat + 5) 0#32)).toNat =
      slotA2 ws bwvBv.toNat := bv32_zext64_toNat_sv _
  have hP0 := bv64_add1_c
    (x := BitVec.setWidth 64 (ws.getD (8 * bwvBv.toNat + 5) 0#32))
    (by rw [hA2Eq]; exact sv_lt_pow64_of_le_len hBwvA2 hMax)
  floop_inv
    (inv := fun (vp, vcnt, vdn, ()) ml =>
      vp.toNat ≤ raw.length ∧ vcnt.toNat ≤ vp.toNat ∧ (vdn = 0 ∨ vdn = 1) ∧
      ∃ (err1 : Nat) (ws1 : List (BitVec 32)) (vids : List Nat),
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err1 ws1 ⋆ R) ml ∧
        StepVSlotsSameCore ms ws ws1 ∧ StepVShellMemoOk raw ms ws1 ∧ vids.length = vcnt.toNat ∧
        ∀ vid ∈ vids, vid < ms ∧ slotKind ws1 vid = stepKOcs ∧ slotA1 ws1 vid = 0 ∧
          StepVShellOk raw ms ws1 (slotA0 ws1 vid))
    (μ := fun (vp, _, vdn, ()) => (raw.length - vp.toNat) * 2 + (if vdn = 0 then 1 else 0))
  · fjump
    exact ⟨by rw [hP0, hA2Eq]; exact hBwvA2, Nat.zero_le _, Or.inl rfl,
      ⟨errCode, ws, [], hm, sameCore_refl hWsLen, hMemo, rfl,
       fun _ h => absurd h List.not_mem_nil⟩⟩
  · rename_i hM hvpLe hVcLe hVdn err1 ws1 vids hm1 hSc1 hMemo1 hVidLen hVidsOk
    have hWf1 := sameCore_preserves_slotsWf hSc1 hWf
    obtain ⟨RBuf1, hBufR1⟩ := stepv_state_as_buf hm1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hdn0 : vdn = 0 := by assumption
        apply wp_load_desc_buf hm1; sym => fsteps_nogrp; ftactic =>
        apply wp_load_desc_len hm1; sym => fsteps_nogrp; ftactic =>
        apply wp_call_stepv_parse_ref (posBv := vp) hRef hLenEq (Or.inr hvpLe) hMsLe hBufR1
        intro vrf hvrf
        sym =>
          fsteps_nogrp
          · ftactic =>
            apply wp_store_err_imm hm1; intro hmE
            sym => fsteps_nogrp; ftactic =>
              exact hQ 0#64 _ ws1 _ (Or.inl rfl) hSc1 hMemo1 (fun h => by cases h) hmE
          · ftactic =>
            rcases hvrf with h0 | ⟨hGtR, hLeR, _, hVidLt⟩
            · exact absurd h0 (by assumption)
            · rw [hMsEq] at hVidLt
              let vidBv := vrf &&& 0xFFFFFFFF#64
              apply wp_join_group (ts := [])
                (P := fun () mle =>
                  (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err1 ws1 ⋆ R) mle)
              · intro _ _ mle hmle; try dsimp only [Blocks.get]
                sym => fsteps_nogrp; ftactic =>
                apply wp_store_err_imm hmle; intro hmE
                exact hQ 0#64 _ ws1 _ (Or.inl rfl) hSc1 hMemo1 (fun h => by cases h) hmE
              · intro _ _
                sym => fsteps_nogrp; ftactic =>
                apply wp_load_slot0 hm1 hVidLt
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hm1
                  · ftactic =>
                    apply wp_load_slot (f := 4) hm1 hVidLt (by decide)
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hm1
                      · ftactic =>
                        have hVidK : slotKind ws1 vidBv.toNat = stepKOcs := by
                          have h : ws1.getD (8 * vidBv.toNat) 0#32 = (8 : BitVec 32) :=
                            by assumption
                          unfold slotKind; rw [h]; rfl
                        have hVidA1 : slotA1 ws1 vidBv.toNat = 0 := by
                          have h : ws1.getD (8 * vidBv.toNat + 4) 0#32 = 0 := by assumption
                          unfold slotA1; rw [h]; rfl
                        have hCsLt : slotA0 ws1 vidBv.toNat < ms :=
                          (hWf1.2 vidBv.toNat hVidLt (by rw [hVidK]; decide)).2.2.1
                            (by right; right; right; right; left; exact hVidK)
                        apply wp_load_slot (f := 3) hm1 hVidLt (by decide)
                        sym => fsteps_nogrp; ftactic =>
                        have hCsEq : (BitVec.setWidth 64
                            (ws1.getD (8 * vidBv.toNat + 3) 0#32)).toNat =
                            slotA0 ws1 vidBv.toNat := bv32_zext64_toNat_sv _
                        apply wp_call_stepv_check_shell hShell
                          (by rw [hCsEq]; exact hCsLt) hWf1 hMemo1 hm1
                        intro rsh err2 ws2 m2 hrsh hSc12 hMemo2 hShOk hm2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            exact hQ 0#64 err2 ws2 m2 (Or.inl rfl)
                              (sameCore_trans hSc1 hSc12) hMemo2 (fun h => by cases h) hm2
                          · ftactic =>
                            have hr1 : rsh = 1#64 := hrsh.resolve_left (by assumption)
                            have hSc2 := sameCore_trans hSc1 hSc12
                            obtain ⟨RBuf2, hBufR2⟩ := stepv_state_as_buf hm2
                            apply wp_load_desc_buf hm2; sym => fsteps_nogrp; ftactic =>
                            apply wp_load_desc_len hm2; sym => fsteps_nogrp; ftactic =>
                            apply wp_call_stepv_skip_ws (posBv := vrf >>> 32#64) hSkipWs
                              hLenEq (Or.inr hLeR) hBufR2; intro vp2 hvp2
                            apply wp_join_group (ts := [])
                              (P := fun () mle =>
                                (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err2
                                  ws2 ⋆ R) mle)
                            · intro _ _ mle hmle; try dsimp only [Blocks.get]
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_store_err_imm hmle; intro hmE
                              exact hQ 0#64 _ ws2 _ (Or.inl rfl) hSc2 hMemo2
                                (fun h => by cases h) hmE
                            · intro _ _
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hm2
                                · ftactic =>
                                  apply wp_load_desc_len hm2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hm2
                                    · ftactic =>
                                      rcases hvp2 with hE | ⟨hGe2, hLe2, _⟩
                                      · exact absurd hE (by assumption)
                                      · have hvp2Lt : vp2.toNat < raw.length := by
                                          rw [← hLenEq]; exact Nat.lt_of_not_le (by assumption)
                                        have hvc1 := bv64_add1_c (x := vcnt)
                                          (sv_succ_lt_pow64_of_le_len
                                            (Nat.le_trans hVcLe hvpLe) hMax)
                                        have hVids2 : ∀ vid ∈ vids ++ [vidBv.toNat],
                                            vid < ms ∧ slotKind ws2 vid = stepKOcs ∧
                                            slotA1 ws2 vid = 0 ∧
                                            StepVShellOk raw ms ws2 (slotA0 ws2 vid) := by
                                          intro vid hvid
                                          simp only [List.mem_append,
                                            List.mem_singleton] at hvid
                                          rcases hvid with hm | rfl
                                          · rcases hVidsOk vid hm with ⟨h1, h2, h3, h4⟩
                                            rcases hSc12.2.2 vid h1 with
                                              ⟨c1, _, _, ca0, ca1, _⟩
                                            exact ⟨h1, c1.symm.trans h2,
                                              ca1.symm.trans h3,
                                              ca0 ▸ sameCore_preserves_shellOk hSc12 h4⟩
                                          · rcases hSc12.2.2 vidBv.toNat hVidLt with
                                              ⟨c1, _, _, ca0, ca1, _⟩
                                            exact ⟨hVidLt, c1.symm.trans hVidK,
                                              ca1.symm.trans hVidA1,
                                              by rw [← ca0, ← hCsEq]; exact hShOk hr1⟩
                                        apply wp_join_group (ts := [i64, i64])
                                          (P := fun (vp', vdn', ()) mlb =>
                                            (raw.length - vp'.toNat) * 2 +
                                              (if vdn' = 0 then 1 else 0) <
                                            (raw.length - vp.toNat) * 2 +
                                              (if vdn = 0 then 1 else 0) ∧
                                            mlb = m2 ∧ vp'.toNat ≤ raw.length ∧
                                            (vcnt + 1).toNat ≤ vp'.toNat ∧
                                            (vdn' = 0 ∨ vdn' = 1))
                                        · rintro _ ⟨vp', vdn', ⟨⟩⟩ mlb
                                            ⟨hDec, hmlb, hp'L, hc'L, hdn'⟩
                                          rw [hmlb]; try dsimp only [Blocks.get]
                                          exact hM (vp', vcnt + 1, vdn', ()) m2 hDec
                                            ⟨hp'L, hc'L, hdn',
                                             ⟨err2, ws2, vids ++ [vidBv.toNat], hm2,
                                              hSc2, hMemo2, by simp [hVidLen]; exact hvc1.symm,
                                              hVids2⟩⟩
                                        · intro _ _
                                          sym => fsteps_nogrp; ftactic =>
                                          apply wp_load_desc_buf hm2
                                          sym => fsteps_nogrp; ftactic =>
                                          apply wp_load8_buf (stepv_state_buf hm2)
                                            hvp2Lt
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              have h1 := bv64_add1_c (x := vp2)
                                                (sv_lt_pow64_of_le_len
                                                  (Nat.succ_le_of_lt hvp2Lt) hMax)
                                              have hvpLt2 : vp.toNat < vp2.toNat :=
                                                Nat.lt_of_lt_of_le hGtR hGe2
                                              have hvp21Le : (vp2 + 1).toNat ≤ raw.length :=
                                                h1 ▸ Nat.succ_le_of_lt hvp2Lt
                                              have hVc1Le : (vcnt + 1).toNat ≤ (vp2 + 1).toNat :=
                                                hvc1 ▸ h1 ▸ Nat.add_le_add_right
                                                  (Nat.le_trans hVcLe (Nat.le_of_lt hvpLt2)) 1
                                              exact ⟨bv64_meas_step
                                                (h1 ▸ Nat.lt_succ_of_lt hvpLt2) hvp21Le,
                                                rfl, hvp21Le, hVc1Le, hVdn⟩
                                            · ftactic =>
                                              apply wp_load_desc_buf hm2
                                              sym => fsteps_nogrp; ftactic =>
                                              apply wp_load8_buf (stepv_state_buf hm2)
                                                hvp2Lt
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                  have hvpLt2 : vp.toNat < vp2.toNat :=
                                                    Nat.lt_of_lt_of_le hGtR hGe2
                                                  exact ⟨by
                                                    rw [hdn0]
                                                    exact bv64_meas_done (Nat.le_of_lt hvpLt2) hLe2,
                                                    rfl, hLe2,
                                                    hvc1 ▸ Nat.succ_le_of_lt
                                                      (Nat.lt_of_le_of_lt hVcLe hvpLt2),
                                                    Or.inr rfl⟩
                                                · ftactic =>
                                                  apply wp_store_err_imm hm2
                                                  intro hmE
                                                  exact hQ 0#64 _ ws2 _
                                                    (Or.inl rfl) hSc2 hMemo2
                                                    (fun h => by cases h) hmE
      · ftactic =>
        apply wp_store_err_imm hm1; intro hmE
        exact hQ 0#64 _ ws1 _ (Or.inl rfl) hSc1 hMemo1 (fun h => by cases h) hmE
      · ftactic =>
        have hVcPos : vids.length ≥ 1 := by
          have hne : vcnt ≠ 0 := by assumption
          rw [hVidLen]
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        exact hQ 1#64 err1 ws1 _ (Or.inr rfl) hSc1 hMemo1
          (fun _ => ⟨hBwv, (hSc1.2.2 bwvBv.toNat hBwv).1.symm.trans hBwvK,
            vids, hVcPos, hVidsOk⟩) hm1

/-! ## 3. Functions `30`–`31` (`check_roots`, `verify_bytes`) & `brepStepVerifySegCert` -/

private def AbsrItemOk (raw : List UInt8) (ms : Nat) (ws : List (BitVec 32)) (it : Nat) : Prop :=
  it < ms ∧
  ((slotKind ws it = stepKMsb ∧ StepVShellOk raw ms ws (slotA0 ws it)) ∨
   (slotKind ws it = stepKBwv ∧ StepVShellOk raw ms ws (slotA0 ws it) ∧
     StepVBwvVoidsOk raw ms ws it) ∨
   (slotKind ws it = stepKMapped ∧ slotA0 ws it < ms ∧
     slotKind ws (slotA0 ws it) = stepKRepmap ∧ slotA1 ws (slotA0 ws it) < ms ∧
     slotKind ws (slotA1 ws (slotA0 ws it)) = stepKAbsr) ∨
   slotKind ws it = stepKAx2)

private theorem sameCore_preserves_absrItemOk {raw : List UInt8} {ms it : Nat}
    {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : AbsrItemOk raw ms w1 it) :
    AbsrItemOk raw ms w2 it := by
  rcases h with ⟨hIt, hCase⟩
  rcases hs.2.2 it hIt with ⟨ck, _, _, ca0, _, _⟩
  refine ⟨hIt, ?_⟩
  rcases hCase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | h1
  · exact Or.inl ⟨ck.symm.trans h1, ca0 ▸ sameCore_preserves_shellOk hs h2⟩
  · exact Or.inr (Or.inl ⟨ck.symm.trans h1, ca0 ▸ sameCore_preserves_shellOk hs h2,
      sameCore_preserves_bwvVoidsOk hs h3⟩)
  · rcases hs.2.2 (slotA0 w1 it) h2 with ⟨c2, _, _, _, ca1, _⟩
    rcases hs.2.2 (slotA1 w1 (slotA0 w1 it)) h4 with ⟨c3, _, _, _, _, _⟩
    exact Or.inr (Or.inr (Or.inl ⟨ck.symm.trans h1, ca0 ▸ h2,
      by rw [← ca0, ← c2]; exact h3, by rw [← ca0, ← ca1]; exact h4,
      by rw [← ca0, ← ca1, ← c3]; exact h5⟩))
  · exact Or.inr (Or.inr (Or.inr (ck.symm.trans h1)))

private def RootsPrefixOk (raw : List UInt8) (ms lim : Nat) (sdrL : BitVec 64)
    (ws1 : List (BitVec 32)) : Prop :=
  (sdrL ≠ 0 → ∃ sdrId, 1 ≤ sdrId ∧ sdrId < ms ∧ slotKind ws1 sdrId = stepKSdr ∧
    slotA0 ws1 sdrId < ms ∧ slotKind ws1 (slotA0 ws1 sdrId) = stepKPds ∧
    slotA1 ws1 sdrId < ms ∧ slotKind ws1 (slotA1 ws1 sdrId) = stepKAbsr) ∧
  (∀ j, 1 ≤ j → j < lim → slotKind ws1 j = stepKApd →
    slotA0 ws1 j < ms ∧ slotKind ws1 (slotA0 ws1 j) = stepKAppctx) ∧
  (∀ j, 1 ≤ j → j < lim → slotKind ws1 j = stepKSdr →
    slotA0 ws1 j < ms ∧ slotKind ws1 (slotA0 ws1 j) = stepKPds) ∧
  (∀ j, 1 ≤ j → j < lim → slotKind ws1 j = stepKAbsr →
    slotA0 ws1 j < ms ∧ slotKind ws1 (slotA0 ws1 j) = stepKCtx3d ∧
    ∃ its : List Nat, its.length ≥ 1 ∧
      (∃ it ∈ its, slotKind ws1 it = stepKMsb ∨ slotKind ws1 it = stepKBwv ∨
        slotKind ws1 it = stepKMapped) ∧
      ∀ it ∈ its, AbsrItemOk raw ms ws1 it)

private theorem roots_apd_step {raw : List UInt8} {ms id : Nat} {sdrL : BitVec 64}
    {ws : List (BitVec 32)} (hKApd : slotKind ws id = stepKApd)
    (hAcLt : slotA0 ws id < ms) (hAcK : slotKind ws (slotA0 ws id) = stepKAppctx)
    (hPref : RootsPrefixOk raw ms id sdrL ws) :
    RootsPrefixOk raw ms (id + 1) sdrL ws := by
  rcases hPref with ⟨hSdrW, hApdAll, hSdrAll, hAbsrAll⟩
  refine ⟨hSdrW, fun j hj1 hj2 hjK => ?_, fun j hj1 hj2 hjK => ?_, fun j hj1 hj2 hjK => ?_⟩
  · by_cases h : j = id
    · subst h; exact ⟨hAcLt, hAcK⟩
    · exact hApdAll j hj1 (sv_lt_of_le_succ_ne hj2 h) hjK
  · have hne : j ≠ id := fun h => by subst h; rw [hKApd] at hjK; exact absurd hjK (by decide)
    exact hSdrAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK
  · have hne : j ≠ id := fun h => by subst h; rw [hKApd] at hjK; exact absurd hjK (by decide)
    exact hAbsrAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK

private theorem roots_sdr_step {raw : List UInt8} {ms id : Nat} {sdrL' : BitVec 64}
    {ws : List (BitVec 32)} (hKSdr : slotKind ws id = stepKSdr)
    (hPdLt : slotA0 ws id < ms) (hPdK : slotKind ws (slotA0 ws id) = stepKPds)
    (hSdr' : sdrL' ≠ 0 → ∃ sId, 1 ≤ sId ∧ sId < ms ∧ slotKind ws sId = stepKSdr ∧
      slotA0 ws sId < ms ∧ slotKind ws (slotA0 ws sId) = stepKPds ∧
      slotA1 ws sId < ms ∧ slotKind ws (slotA1 ws sId) = stepKAbsr)
    (hApdAll : ∀ j, 1 ≤ j → j < id → slotKind ws j = stepKApd →
      slotA0 ws j < ms ∧ slotKind ws (slotA0 ws j) = stepKAppctx)
    (hSdrAll : ∀ j, 1 ≤ j → j < id → slotKind ws j = stepKSdr →
      slotA0 ws j < ms ∧ slotKind ws (slotA0 ws j) = stepKPds)
    (hAbsrAll : ∀ j, 1 ≤ j → j < id → slotKind ws j = stepKAbsr →
      slotA0 ws j < ms ∧ slotKind ws (slotA0 ws j) = stepKCtx3d ∧
      ∃ its : List Nat, its.length ≥ 1 ∧
        (∃ it ∈ its, slotKind ws it = stepKMsb ∨ slotKind ws it = stepKBwv ∨
          slotKind ws it = stepKMapped) ∧
        ∀ it ∈ its, AbsrItemOk raw ms ws it) :
    RootsPrefixOk raw ms (id + 1) sdrL' ws := by
  refine ⟨hSdr', fun j hj1 hj2 hjK => ?_, fun j hj1 hj2 hjK => ?_, fun j hj1 hj2 hjK => ?_⟩
  · have hne : j ≠ id := fun h => by subst h; rw [hKSdr] at hjK; exact absurd hjK (by decide)
    exact hApdAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK
  · by_cases h : j = id
    · subst h; exact ⟨hPdLt, hPdK⟩
    · exact hSdrAll j hj1 (sv_lt_of_le_succ_ne hj2 h) hjK
  · have hne : j ≠ id := fun h => by subst h; rw [hKSdr] at hjK; exact absurd hjK (by decide)
    exact hAbsrAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK

private theorem roots_absr_done_step {raw : List UInt8} {ms id : Nat} {sdrL : BitVec 64}
    {ws1 ws2 : List (BitVec 32)} {its : List Nat}
    (hidLt : id < ms) (hKAb : slotKind ws1 id = stepKAbsr) (hSc12 : StepVSlotsSameCore ms ws1 ws2)
    (hCtxLt : slotA0 ws1 id < ms) (hCtxK : slotKind ws1 (slotA0 ws1 id) = stepKCtx3d)
    (hPref : RootsPrefixOk raw ms id sdrL ws1)
    (hLenI : its.length ≥ 1)
    (hExI : ∃ it ∈ its, slotKind ws2 it = stepKMsb ∨ slotKind ws2 it = stepKBwv ∨
      slotKind ws2 it = stepKMapped)
    (hItsOk : ∀ it ∈ its, AbsrItemOk raw ms ws2 it) :
    RootsPrefixOk raw ms (id + 1) sdrL ws2 := by
  rcases hPref with ⟨hSdrW, hApdAll, hSdrAll, hAbsrAll⟩
  refine ⟨fun hnz => ?_, fun j hj1 hj2 hjK => ?_, fun j hj1 hj2 hjK => ?_,
    fun j hj1 hj2 hjK => ?_⟩
  · rcases hSdrW hnz with ⟨sId, hs1, hs2, hsK, hsA0, hsPd, hsA1, hsAb⟩
    rcases hSc12.2.2 sId hs2 with ⟨c1, _, _, ca0, ca1, _⟩
    rcases hSc12.2.2 (slotA0 ws1 sId) hsA0 with ⟨c0, _, _, _, _, _⟩
    rcases hSc12.2.2 (slotA1 ws1 sId) hsA1 with ⟨c2, _, _, _, _, _⟩
    exact ⟨sId, hs1, hs2, c1.symm.trans hsK, ca0 ▸ hsA0, by rw [← ca0, ← c0]; exact hsPd,
      ca1 ▸ hsA1, by rw [← ca1, ← c2]; exact hsAb⟩
  · have hjMs : j < ms := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj2) hidLt
    have hjK1 : slotKind ws1 j = stepKApd := (hSc12.2.2 j hjMs).1.trans hjK
    have hne : j ≠ id := fun h => by rw [h, hKAb] at hjK1; cases hjK1
    rcases hApdAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK1 with ⟨hA, hK⟩
    rcases hSc12.2.2 j hjMs with ⟨_, _, _, ca0, _, _⟩
    rcases hSc12.2.2 (slotA0 ws1 j) hA with ⟨c0, _, _, _, _, _⟩
    exact ⟨ca0 ▸ hA, by rw [← ca0, ← c0]; exact hK⟩
  · have hjMs : j < ms := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj2) hidLt
    have hjK1 : slotKind ws1 j = stepKSdr := (hSc12.2.2 j hjMs).1.trans hjK
    have hne : j ≠ id := fun h => by rw [h, hKAb] at hjK1; cases hjK1
    rcases hSdrAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK1 with ⟨hA, hK⟩
    rcases hSc12.2.2 j hjMs with ⟨_, _, _, ca0, _, _⟩
    rcases hSc12.2.2 (slotA0 ws1 j) hA with ⟨c0, _, _, _, _, _⟩
    exact ⟨ca0 ▸ hA, by rw [← ca0, ← c0]; exact hK⟩
  · by_cases heq : j = id
    · subst heq
      rcases hSc12.2.2 j hidLt with ⟨_, _, _, ca0, _, _⟩
      rcases hSc12.2.2 (slotA0 ws1 j) hCtxLt with ⟨c0, _, _, _, _, _⟩
      exact ⟨ca0 ▸ hCtxLt, by rw [← ca0, ← c0]; exact hCtxK, its, hLenI, hExI, hItsOk⟩
    · have hjMs : j < ms := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj2) hidLt
      have hjK1 : slotKind ws1 j = stepKAbsr := (hSc12.2.2 j hjMs).1.trans hjK
      rcases hAbsrAll j hj1 (sv_lt_of_le_succ_ne hj2 heq) hjK1 with
        ⟨hC, hCK, its0, hl0, ⟨it0, hit0, hk0⟩, hall0⟩
      rcases hSc12.2.2 j hjMs with ⟨_, _, _, ca0, _, _⟩
      rcases hSc12.2.2 (slotA0 ws1 j) hC with ⟨c0, _, _, _, _, _⟩
      have hit0Lt := (hall0 it0 hit0).1
      exact ⟨ca0 ▸ hC, by rw [← ca0, ← c0]; exact hCK, its0, hl0,
        ⟨it0, hit0, (hSc12.2.2 it0 hit0Lt).1 ▸ hk0⟩,
        fun it hit => sameCore_preserves_absrItemOk hSc12 (hall0 it hit)⟩

private theorem roots_other_step {raw : List UInt8} {ms id : Nat} {sdrL : BitVec 64}
    {ws : List (BitVec 32)}
    (hNeApd : slotKind ws id ≠ stepKApd) (hNeSdr : slotKind ws id ≠ stepKSdr)
    (hNeAb : slotKind ws id ≠ stepKAbsr) (hPref : RootsPrefixOk raw ms id sdrL ws) :
    RootsPrefixOk raw ms (id + 1) sdrL ws := by
  rcases hPref with ⟨hSdrW, hApdAll, hSdrAll, hAbsrAll⟩
  refine ⟨hSdrW, fun j hj1 hj2 hjK => ?_, fun j hj1 hj2 hjK => ?_, fun j hj1 hj2 hjK => ?_⟩
  · have hne : j ≠ id := fun h => hNeApd (h ▸ hjK)
    exact hApdAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK
  · have hne : j ≠ id := fun h => hNeSdr (h ▸ hjK)
    exact hSdrAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK
  · have hne : j ≠ id := fun h => hNeAb (h ▸ hjK)
    exact hAbsrAll j hj1 (sv_lt_of_le_succ_ne hj2 hne) hjK

private theorem absr_push_msb {raw : List UInt8} {ms it cs : Nat} {ws2 ws3 : List (BitVec 32)}
    {its : List Nat}
    (hItLt : it < ms) (hKMsb : slotKind ws2 it = stepKMsb) (hCsEq : cs = slotA0 ws2 it)
    (hSc23 : StepVSlotsSameCore ms ws2 ws3)
    (hItsOk : ∀ x ∈ its, AbsrItemOk raw ms ws2 x) (hSh : StepVShellOk raw ms ws3 cs) :
    ((1 : BitVec 64) ≠ 0 → (its ++ [it]).length ≥ 1 ∧
      ∃ x ∈ its ++ [it], slotKind ws3 x = stepKMsb ∨ slotKind ws3 x = stepKBwv ∨
        slotKind ws3 x = stepKMapped) ∧
    ∀ x ∈ its ++ [it], AbsrItemOk raw ms ws3 x := by
  rcases hSc23.2.2 it hItLt with ⟨ck, _, _, ca0, _, _⟩
  refine ⟨fun _ => ⟨by simp, it, by simp, Or.inl (ck.symm.trans hKMsb)⟩, fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hm | rfl
  · exact sameCore_preserves_absrItemOk hSc23 (hItsOk x hm)
  · exact ⟨hItLt, Or.inl ⟨ck.symm.trans hKMsb, by rw [← ca0, ← hCsEq]; exact hSh⟩⟩

private theorem absr_push_bwv {raw : List UInt8} {ms it cs : Nat} {ws2 ws3 ws4 : List (BitVec 32)}
    {its : List Nat}
    (hItLt : it < ms) (hKBwv : slotKind ws2 it = stepKBwv) (hCsEq : cs = slotA0 ws2 it)
    (hSc23 : StepVSlotsSameCore ms ws2 ws3) (hSc34 : StepVSlotsSameCore ms ws3 ws4)
    (hItsOk : ∀ x ∈ its, AbsrItemOk raw ms ws2 x) (hSh : StepVShellOk raw ms ws3 cs)
    (hBw : StepVBwvVoidsOk raw ms ws4 it) :
    ((1 : BitVec 64) ≠ 0 → (its ++ [it]).length ≥ 1 ∧
      ∃ x ∈ its ++ [it], slotKind ws4 x = stepKMsb ∨ slotKind ws4 x = stepKBwv ∨
        slotKind ws4 x = stepKMapped) ∧
    ∀ x ∈ its ++ [it], AbsrItemOk raw ms ws4 x := by
  have hSc24 := sameCore_trans hSc23 hSc34
  rcases hSc24.2.2 it hItLt with ⟨ck, _, _, ca0, _, _⟩
  refine ⟨fun _ => ⟨by simp, it, by simp, Or.inr (Or.inl (ck.symm.trans hKBwv))⟩, fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hm | rfl
  · exact sameCore_preserves_absrItemOk hSc24 (hItsOk x hm)
  · have hSh4 := sameCore_preserves_shellOk hSc34 hSh
    exact ⟨hItLt, Or.inr (Or.inl ⟨ck.symm.trans hKBwv, by rw [← ca0, ← hCsEq]; exact hSh4, hBw⟩)⟩

private theorem absr_push_mapped {raw : List UInt8} {ms it : Nat} {ws2 : List (BitVec 32)}
    {its : List Nat}
    (hItLt : it < ms) (hKMp : slotKind ws2 it = stepKMapped)
    (hRmLt : slotA0 ws2 it < ms) (hRmK : slotKind ws2 (slotA0 ws2 it) = stepKRepmap)
    (hTgLt : slotA1 ws2 (slotA0 ws2 it) < ms)
    (hTgK : slotKind ws2 (slotA1 ws2 (slotA0 ws2 it)) = stepKAbsr)
    (hItsOk : ∀ x ∈ its, AbsrItemOk raw ms ws2 x) :
    ((1 : BitVec 64) ≠ 0 → (its ++ [it]).length ≥ 1 ∧
      ∃ x ∈ its ++ [it], slotKind ws2 x = stepKMsb ∨ slotKind ws2 x = stepKBwv ∨
        slotKind ws2 x = stepKMapped) ∧
    ∀ x ∈ its ++ [it], AbsrItemOk raw ms ws2 x := by
  refine ⟨fun _ => ⟨by simp, it, by simp, Or.inr (Or.inr hKMp)⟩, fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hm | rfl
  · exact hItsOk x hm
  · exact ⟨hItLt, Or.inr (Or.inr (Or.inl ⟨hKMp, hRmLt, hRmK, hTgLt, hTgK⟩))⟩

private theorem absr_push_ax2 {raw : List UInt8} {ms it : Nat} {hs : BitVec 64}
    {ws2 : List (BitVec 32)}
    {its : List Nat} (hItLt : it < ms) (hKAx : slotKind ws2 it = stepKAx2)
    (hHasSol : hs ≠ 0 → its.length ≥ 1 ∧
      ∃ x ∈ its, slotKind ws2 x = stepKMsb ∨ slotKind ws2 x = stepKBwv ∨
        slotKind ws2 x = stepKMapped)
    (hItsOk : ∀ x ∈ its, AbsrItemOk raw ms ws2 x) :
    (hs ≠ 0 → (its ++ [it]).length ≥ 1 ∧
      ∃ x ∈ its ++ [it], slotKind ws2 x = stepKMsb ∨ slotKind ws2 x = stepKBwv ∨
        slotKind ws2 x = stepKMapped) ∧
    ∀ x ∈ its ++ [it], AbsrItemOk raw ms ws2 x := by
  refine ⟨fun hnz => ?_, fun x hx => ?_⟩
  · rcases hHasSol hnz with ⟨_, x0, hx0, hk0⟩
    exact ⟨by simp, x0, List.mem_append_left _ hx0, hk0⟩
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · exact hItsOk x hm
    · exact ⟨hItLt, Or.inr (Or.inr (Or.inr hKAx))⟩

private theorem wp_roots_absr_comma_step {Γ : Env} {Q : Cont [i64]} {X : XPost} {ml3 : Mem 64}
    {h1 h2 h3 h4 : Ty.bool = i64.mask}
    {descPtr bufPtr slotsPtr p rf dn : BitVec 64}
    {raw : List UInt8} {ms flags err3 : Nat} {ws3 : List (BitVec 32)} {R : Mem 64 → Prop}
    {hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec}
    {kBack : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hMax : raw.length ≤ stepVMaxLen) (hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length)
    (hGtR : p.toNat < (rf >>> 32#64).toNat) (hLeR : (rf >>> 32#64).toNat ≤ raw.length)
    (hDn : dn = 0 ∨ dn = 1) (hdn0 : dn = 0)
    (hm3 : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err3 ws3 ⋆ R) ml3)
    (hFail3 : ∀ {ml : Mem 64} (errV : BitVec 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws3 ⋆ R)
        (storeMem ml i64 (descPtr + 40#64) errV) →
      Q (0#64, ()) (storeMem ml i64 (descPtr + 40#64) errV))
    (hBack : ∀ p' dn' : BitVec 64,
      (raw.length - p'.toNat) * 2 + (if dn' = 0 then 1 else 0) <
        (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0) →
      p'.toNat ≤ raw.length → (dn' = 0 ∨ dn' = 1) →
      wp Γ Q X (kBack (p', dn', PUnit.unit)) ml3) :
    wp Γ Q X
      (Expr.load i64 (Arg.var descPtr) fun bf1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var descPtr, Arg.imm 8, PUnit.unit)) fun l1p =>
      Expr.load i64 (Arg.var l1p.1) fun ln1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
        (Arg.var rf, Arg.imm 32, PUnit.unit)) fun rfhi =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
        (Arg.var bf1, Arg.var ln1, Arg.var rfhi.1, PUnit.unit) fun p2 =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
            Expr.store (t := i64) (Arg.imm 609) (Arg.var pe.1) (Expr.ret (Arg.imm 0, PUnit.unit)))
          Blocks.nil)
        fun Je =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
          (Arg.var p2.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, PUnit.unit)) fun be1 =>
        Expr.jnz (Arg.var be1.1) (Expr.jump Je.1 PUnit.unit)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var descPtr, Arg.imm 8, PUnit.unit)) fun l2p =>
          Expr.load i64 (Arg.var l2p.1) fun ln2 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
            (Arg.var p2.1, Arg.var ln2, PUnit.unit)) fun be2 =>
          Expr.jnz (Arg.var be2.1) (Expr.jump Je.1 PUnit.unit)
            (Expr.group (sig := [[i64, i64]])
              (fun _ => Blocks.cons kBack Blocks.nil)
              fun Jb =>
              Expr.load i64 (Arg.var descPtr) fun bf2 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var bf2, Arg.var p2.1, PUnit.unit)) fun bp1 =>
              Expr.load i8 (Arg.var bp1.1) fun ch1 =>
              Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch1, PUnit.unit))
                fun c1u =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
                (Arg.var c1u.1, Arg.imm 44, PUnit.unit)) fun isc =>
              Expr.jnz (Arg.var isc.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var p2.1, Arg.imm 1, PUnit.unit)) fun p2n =>
                  Expr.jump Jb.1 (Arg.var p2n.1, Arg.var dn, PUnit.unit))
                (Expr.load i64 (Arg.var descPtr) fun bf3 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var bf3, Arg.var p2.1, PUnit.unit)) fun bp2 =>
                Expr.load i8 (Arg.var bp2.1) fun ch2 =>
                Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch2, PUnit.unit))
                  fun c2u =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                  (Arg.var c2u.1, Arg.imm 41, PUnit.unit)) fun isr =>
                Expr.jnz (Arg.var isr.1)
                  (Expr.jump Jb.1 (Arg.var p2.1, Arg.imm 1, PUnit.unit))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
                    Expr.store (t := i64) (Arg.imm 610) (Arg.var pe.1)
                      (Expr.ret (Arg.imm 0, PUnit.unit))))))) ml3 := by
  obtain ⟨RBuf3, hBufR3⟩ := stepv_state_as_buf hm3
  apply wp_load_desc_buf hm3; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_len hm3; sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepv_skip_ws (posBv := rf >>> 32#64) hSkipWs hLenEq (Or.inr hLeR) hBufR3
  intro p2 hp2
  intro Je ⟨hJe, _⟩
  have hErrJe : Je.1 PUnit.unit ml3 := hJe PUnit.unit ml3 (wp_err_ret_imm hm3 (hFail3 _))
  apply wp_cmp_eq_jnz
  · intro _; exact hErrJe
  · intro hp2Ne
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_desc_len hm3
    sym =>
      fsteps_nogrp
      · ftactic => exact hErrJe
      · ftactic =>
        rcases hp2 with hE | ⟨hGe2, hLe2, _⟩
        · exact absurd hE hp2Ne
        · have hp2Lt : p2.toNat < raw.length := by
            rw [← hLenEq]; exact Nat.lt_of_not_le (by assumption)
          have hpLtP2 : p.toNat < p2.toNat := Nat.lt_of_lt_of_le hGtR hGe2
          intro Jb ⟨hJb, _⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_load_desc_buf hm3; sym => fsteps_nogrp; ftactic =>
          apply wp_load8_buf (stepv_state_buf hm3) hp2Lt
          sym =>
            fsteps_nogrp
            · ftactic =>
              have h1 := bv64_add1_c (x := p2)
                (sv_lt_pow64_of_le_len (Nat.succ_le_of_lt hp2Lt) hMax)
              exact hJb (p2 + 1, dn, ()) ml3
                (hBack (p2 + 1) dn
                  (bv64_meas_step (by rw [h1]; exact Nat.lt_trans hpLtP2 (Nat.lt_succ_self _))
                    (by rw [h1]; exact Nat.succ_le_of_lt hp2Lt))
                  (by rw [h1]; exact Nat.succ_le_of_lt hp2Lt) hDn)
            · ftactic =>
              apply wp_load_desc_buf hm3; sym => fsteps_nogrp; ftactic =>
              apply wp_load8_buf (stepv_state_buf hm3) hp2Lt
              sym =>
                fsteps_nogrp
                · ftactic =>
                  exact hJb (p2, 1, ()) ml3
                    (hBack p2 1 (by rw [hdn0]; exact bv64_meas_done (Nat.le_of_lt hpLtP2) hLe2)
                      hLe2 (Or.inr rfl))
                · ftactic => exact wp_err_ret_imm hm3 (hFail3 _)

/-- 30. `brep_stepv_check_roots_wp`: proves `StepVRootsOk` (AIC 514 `WR1–WR6` + `SDR -> ABSR`). -/
public theorem brep_stepv_check_roots_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hShell : Γ.Has "brep_stepv_check_shell" brepStepvCheckShellSpec)
    (hBwv : Γ.Has "brep_stepv_check_bwv_voids" brepStepvCheckBwvVoidsSpec) :
    ∀ xs m Q X, brepStepvCheckRootsSpec xs m Q X →
      Func.wp Γ brep_stepv_check_roots.body xs m Q X := by
  dsimp [brep_stepv_check_roots]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hMs2, hWf, hMemo, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length :=
    bv64_ofNat_toNat_sv (sv_lt_pow64_of_le_len (Nat.le_refl _) hMax)
  have hMsEq : (BitVec.ofNat 64 ms).toNat = ms :=
    bv64_ofNat_toNat_sv (sv_lt_pow64_of_le_ms (Nat.le_refl _) hMsMax)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  dsimp only [Func.wp, brep_stepv_check_roots_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (sdrL, id, ()) ml =>
      1 ≤ id.toNat ∧ id.toNat ≤ ms ∧
      ∃ err1 ws1,
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err1 ws1 ⋆ R) ml ∧
        StepVSlotsSameCore ms ws ws1 ∧ StepVShellMemoOk raw ms ws1 ∧
        RootsPrefixOk raw ms id.toNat sdrL ws1)
    (μ := fun (_, id, ()) => ms - id.toNat)
  · fjump
    exact ⟨by decide, Nat.le_trans (by decide) hMs2,
      ⟨errCode, ws, hm, sameCore_refl hWsLen, hMemo,
       fun h => absurd rfl h,
       fun _ hj1 hj2 => absurd (Nat.lt_of_le_of_lt hj1 hj2) (Nat.lt_irrefl _),
       fun _ hj1 hj2 => absurd (Nat.lt_of_le_of_lt hj1 hj2) (Nat.lt_irrefl _),
       fun _ hj1 hj2 => absurd (Nat.lt_of_le_of_lt hj1 hj2) (Nat.lt_irrefl _)⟩⟩
  · rename_i hM hId1 hIdLe err1 ws1 hm1 hSc1 hMemo1 hPref1
    have hWf1 := sameCore_preserves_slotsWf hSc1 hWf
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hidLt : id.toNat < ms := by rw [← hMsEq]; assumption
        apply wp_load_slot0 hm1 hidLt; sym => fsteps_nogrp; ftactic =>
        have hKEq : (BitVec.setWidth 64 (ws1.getD (8 * id.toNat) 0#32)).toNat =
            slotKind ws1 id.toNat := bv32_zext64_toNat_sv _
        apply wp_join_group (ts := [i64])
          (P := fun (sdrL', ()) ml2 =>
            ∃ err2 ws2,
              (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err2 ws2 ⋆ R) ml2 ∧
              StepVSlotsSameCore ms ws ws2 ∧ StepVShellMemoOk raw ms ws2 ∧
              RootsPrefixOk raw ms (id.toNat + 1) sdrL' ws2)
        · rintro _ ⟨sdrL', ⟨⟩⟩ ml2 ⟨err2, ws2, hm2, hSc2, hMemo2, hPref2⟩
          try dsimp only [Blocks.get]
          have h1 := bv64_add1_c (x := id)
            (sv_lt_pow64_of_le_ms (Nat.succ_le_of_lt hidLt) hMsMax)
          sym =>
            fsteps_nogrp
            · ftactic =>
              change ms - (id + 1).toNat < ms - id.toNat
              rw [h1]
              exact Nat.sub_lt_sub_left hidLt (Nat.lt_succ_self _)
            · ftactic =>
              exact ⟨by rw [h1]; exact Nat.le_trans hId1 (Nat.le_succ _),
                by rw [h1]; exact Nat.succ_le_of_lt hidLt,
                ⟨err2, ws2, hm2, hSc2, hMemo2, by rw [h1]; exact hPref2⟩⟩
        · intro Jrt hJrt
          sym =>
            fsteps_nogrp
            · ftactic =>
              -- `STEPK_APD` (2)
              have hKApd : slotKind ws1 id.toNat = stepKApd :=
                slotKind_of_sw64_w (by assumption) (by decide)
              have hAcLt : slotA0 ws1 id.toNat < ms :=
                (hWf1.2 id.toNat hidLt (by rw [hKApd]; decide)).2.2.1 (by simp [hKApd])
              apply wp_load_slot (f := 3) hm1 hidLt (by decide); sym => fsteps_nogrp; ftactic =>
              have hAcEq : (BitVec.setWidth 64 (ws1.getD (8 * id.toNat + 3) 0#32)).toNat =
                  slotA0 ws1 id.toNat := bv32_zext64_toNat_sv _
              apply wp_load_slot0 hm1 (by rw [hAcEq]; exact hAcLt)
              sym =>
                fsteps_nogrp
                · ftactic =>
                  apply wp_store_err_imm hm1; intro hmE
                  exact hQ 0#64 _ ws1 _ (Or.inl rfl) hSc1 (fun h => by cases h) hmE
                · ftactic =>
                  have hAcK : slotKind ws1 (slotA0 ws1 id.toNat) = stepKAppctx :=
                    slotKind_of_mod64 (k := stepKAppctx) (by assumption) (by decide)
                  exact ⟨err1, ws1, hm1, hSc1, hMemo1,
                    roots_apd_step hKApd hAcLt hAcK hPref1⟩
            · ftactic =>
              have hNeApd : slotKind ws1 id.toNat ≠ stepKApd := by
                have h : BitVec.setWidth 64 (ws1.getD (8 * id.toNat) 0#32) ≠ (2 : BitVec 64) :=
                  by assumption
                intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [hKEq, heq]; rfl
              apply wp_peel_fwd1_c; intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                  -- `STEPK_SDR` (3)
                  rcases hPref1 with ⟨hSdrW, hApdAll, hSdrAll, hAbsrAll⟩
                  have hKSdr : slotKind ws1 id.toNat = stepKSdr :=
                    slotKind_of_sw64_w (by assumption) (by decide)
                  have hCore := hWf1.2 id.toNat hidLt (by rw [hKSdr]; decide)
                  have hPdLt : slotA0 ws1 id.toNat < ms := hCore.2.2.1 (by simp [hKSdr])
                  have hRepLt : slotA1 ws1 id.toNat < ms := hCore.2.2.2.1 (by simp [hKSdr])
                  clear hCore hWf1
                  apply wp_load_slot (f := 3) hm1 hidLt (by decide); sym => fsteps_nogrp; ftactic =>
                  apply wp_load_slot (f := 4) hm1 hidLt (by decide); sym => fsteps_nogrp; ftactic =>
                  have hPdEq : (BitVec.setWidth 64 (ws1.getD (8 * id.toNat + 3) 0#32)).toNat =
                      slotA0 ws1 id.toNat := bv32_zext64_toNat_sv _
                  have hRepEq : (BitVec.setWidth 64 (ws1.getD (8 * id.toNat + 4) 0#32)).toNat =
                      slotA1 ws1 id.toNat := bv32_zext64_toNat_sv _
                  apply wp_load_slot0 hm1 (by rw [hPdEq]; exact hPdLt)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      apply wp_store_err_imm hm1; intro hmE
                      exact hQ 0#64 _ ws1 _ (Or.inl rfl) hSc1 (fun h => by cases h) hmE
                    · ftactic =>
                      have hPdK : slotKind ws1 (slotA0 ws1 id.toNat) = stepKPds :=
                        slotKind_of_mod64 (k := stepKPds) (by assumption) (by decide)
                      apply wp_peel_fwd1_c; intro Jsdr hJsdr
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_load_slot0 hm1 (by rw [hRepEq]; exact hRepLt)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hRepAbsr : slotKind ws1 (slotA1 ws1 id.toNat) = stepKAbsr :=
                            slotKind_of_mod64 (k := stepKAbsr) (by assumption) (by decide)
                          exact hJsdr 1 _ (hJ2 1 _ (hJrt (1, ()) _ ⟨err1, ws1, hm1, hSc1, hMemo1,
                            roots_sdr_step hKSdr hPdLt hPdK
                              (fun _ => ⟨id.toNat, hId1, hidLt, hKSdr, hPdLt, hPdK, hRepLt,
                                hRepAbsr⟩)
                              hApdAll hSdrAll hAbsrAll⟩))
                        · ftactic =>
                          exact hJsdr sdrL _ (hJ2 sdrL _ (hJrt (sdrL, ()) _ ⟨err1, ws1, hm1, hSc1,
                            hMemo1, roots_sdr_step hKSdr hPdLt hPdK hSdrW hApdAll hSdrAll
                              hAbsrAll⟩))
                · ftactic =>
                  have hNeSdr : slotKind ws1 id.toNat ≠ stepKSdr := by
                    have h : BitVec.setWidth 64 (ws1.getD (8 * id.toNat) 0#32) ≠
                        (3 : BitVec 64) := by assumption
                    intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [hKEq, heq]; rfl
                  intro Jabsr ⟨hJabsr, _⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      -- `STEPK_ABSR` (4)
                      have hKAb : slotKind ws1 id.toNat = stepKAbsr :=
                        slotKind_of_sw64_w (by assumption) (by decide)
                      have hAbCore := hWf1.2 id.toNat hidLt (by rw [hKAb]; decide)
                      have hCtxLt : slotA0 ws1 id.toNat < ms := hAbCore.2.2.1 (by simp [hKAb])
                      have hA2Le : slotA2 ws1 id.toNat + 1 ≤ raw.length :=
                        hAbCore.2.2.2.2.2.1 (by right; right; right; right; left; exact hKAb)
                      clear hAbCore
                      apply wp_load_slot (f := 3) hm1 hidLt (by decide)
                      sym => fsteps_nogrp; ftactic =>
                      have hCtxEq : (BitVec.setWidth 64 (ws1.getD (8 * id.toNat + 3) 0#32)).toNat =
                          slotA0 ws1 id.toNat := bv32_zext64_toNat_sv _
                      apply wp_load_slot0 hm1 (by rw [hCtxEq]; exact hCtxLt)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          apply wp_store_err_imm hm1; intro hmE
                          exact hQ 0#64 _ ws1 _ (Or.inl rfl) hSc1 (fun h => by cases h) hmE
                        · ftactic =>
                          have hCtxK : slotKind ws1 (slotA0 ws1 id.toNat) = stepKCtx3d :=
                            slotKind_of_mod64 (k := stepKCtx3d) (by assumption) (by decide)
                          apply wp_load_slot (f := 5) hm1 hidLt (by decide)
                          sym => fsteps_nogrp; ftactic =>
                          have hA2Eq : (BitVec.setWidth 64
                              (ws1.getD (8 * id.toNat + 5) 0#32)).toNat =
                              slotA2 ws1 id.toNat := bv32_zext64_toNat_sv _
                          have hP0 := bv64_add1_c
                            (x := BitVec.setWidth 64 (ws1.getD (8 * id.toNat + 5) 0#32))
                            (by rw [hA2Eq]; exact sv_lt_pow64_of_le_len hA2Le hMax)
                          floop_inv
                            (inv := fun (p, hasSol, dn, ()) mlp =>
                              p.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1) ∧
                              ∃ (err2 : Nat) (ws2 : List (BitVec 32)) (its : List Nat),
                                (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err2 ws2 ⋆ R)
                                  mlp ∧
                                StepVSlotsSameCore ms ws1 ws2 ∧ StepVShellMemoOk raw ms ws2 ∧
                                (hasSol ≠ 0 → its.length ≥ 1 ∧
                                  ∃ it ∈ its, slotKind ws2 it = stepKMsb ∨
                                    slotKind ws2 it = stepKBwv ∨ slotKind ws2 it = stepKMapped) ∧
                                ∀ it ∈ its, AbsrItemOk raw ms ws2 it)
                            (μ := fun (p, _, dn, ()) =>
                              (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
                          · fjump
                            exact ⟨by rw [hP0, hA2Eq]; exact hA2Le, Or.inl rfl, ⟨err1, ws1, [], hm1,
                              sameCore_refl hSc1.2.1, hMemo1, fun h => absurd rfl h,
                              fun _ h => absurd h List.not_mem_nil⟩⟩
                          · rename_i hMp hpLe hDn err2 ws2 its hm2 hSc12 hMemo2 hHasSol hItsOk
                            have hSc2 := sameCore_trans hSc1 hSc12
                            have hWf2 := sameCore_preserves_slotsWf hSc2 hWf
                            obtain ⟨RBuf2, hBufR2⟩ := stepv_state_as_buf hm2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hdn0 : dn = 0 := by assumption
                                apply wp_load_desc_buf hm2; sym => fsteps_nogrp; ftactic =>
                                apply wp_load_desc_len hm2; sym => fsteps_nogrp; ftactic =>
                                apply wp_call_stepv_parse_ref (posBv := p) hRef hLenEq (Or.inr hpLe)
                                  hMsLe hBufR2; intro rf hrf
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    apply wp_store_err_imm hm2; intro hmE
                                    exact hQ 0#64 _ ws2 _ (Or.inl rfl) hSc2
                                      (fun h => by cases h) hmE
                                  · ftactic =>
                                    rcases hrf with h0 | ⟨hGtR, hLeR, _, hItLt⟩
                                    · exact absurd h0 (by assumption)
                                    · rw [hMsEq] at hItLt
                                      let itBv := rf &&& 0xFFFFFFFF#64
                                      apply wp_load_slot0 hm2 hItLt; sym => fsteps_nogrp; ftactic =>
                                      have hIkEq : (BitVec.setWidth 64
                                          (ws2.getD (8 * itBv.toNat) 0#32)).toNat =
                                          slotKind ws2 itBv.toNat := bv32_zext64_toNat_sv _
                                      apply wp_join_group (ts := [i64])
                                        (P := fun (hs', ()) mli =>
                                          ∃ err3 ws3,
                                            (StepVStateAt descPtr bufPtr slotsPtr raw ms flags
                                              err3 ws3 ⋆ R) mli ∧
                                            StepVSlotsSameCore ms ws1 ws3 ∧
                                            StepVShellMemoOk raw ms ws3 ∧
                                            (hs' ≠ 0 → (its ++ [itBv.toNat]).length ≥ 1 ∧
                                              ∃ it ∈ its ++ [itBv.toNat],
                                                slotKind ws3 it = stepKMsb ∨
                                                slotKind ws3 it = stepKBwv ∨
                                                slotKind ws3 it = stepKMapped) ∧
                                            ∀ it ∈ its ++ [itBv.toNat], AbsrItemOk raw ms ws3 it)
                                      · rintro _ ⟨hs', ⟨⟩⟩ mli
                                          ⟨err3, ws3, hm3, hSc13, hMemo3, hHs3, hIts3⟩
                                        try dsimp only [Blocks.get]
                                        have hSc3 := sameCore_trans hSc1 hSc13
                                        apply wp_roots_absr_comma_step (hSkipWs := hSkipWs)
                                          hMax hLenEq hGtR hLeR hDn hdn0 hm3
                                          (fun errV hmE => hQ 0#64 errV.toNat ws3 _ (Or.inl rfl)
                                            hSc3 (fun h => by cases h) hmE)
                                        intro p' dn' hDec hp'L hdn'
                                        exact hMp (p', hs', dn', ()) mli hDec
                                          ⟨hp'L, hdn', ⟨err3, ws3, its ++ [itBv.toNat], hm3, hSc13,
                                            hMemo3, hHs3, hIts3⟩⟩
                                      · intro Jit hJit
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hKMsb : slotKind ws2 itBv.toNat = stepKMsb :=
                                              slotKind_of_sw64_w (by assumption) (by decide)
                                            have hCsLt : slotA0 ws2 itBv.toNat < ms :=
                                              (hWf2.2 itBv.toNat hItLt
                                                (by rw [hKMsb]; decide)).2.2.1 (by simp [hKMsb])
                                            apply wp_load_slot (f := 3) hm2 hItLt (by decide)
                                            sym => fsteps_nogrp; ftactic =>
                                            have hCsEq : (BitVec.setWidth 64
                                                (ws2.getD (8 * itBv.toNat + 3) 0#32)).toNat =
                                                slotA0 ws2 itBv.toNat := bv32_zext64_toNat_sv _
                                            apply wp_call_stepv_check_shell hShell
                                              (by rw [hCsEq]; exact hCsLt) hWf2 hMemo2 hm2
                                            intro rsh err3 ws3 m3 hrsh hSc23 hMemo3 hShOk hm3
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                exact hQ 0#64 err3 ws3 m3 (Or.inl rfl)
                                                  (sameCore_trans hSc2 hSc23)
                                                  (fun h => by cases h) hm3
                                              · ftactic =>
                                                have hr1 : rsh = 1#64 :=
                                                  hrsh.resolve_left (by assumption)
                                                have hP := absr_push_msb hItLt hKMsb hCsEq
                                                  hSc23 hItsOk (hShOk hr1)
                                                exact ⟨err3, ws3, hm3,
                                                  sameCore_trans hSc12 hSc23, hMemo3, hP.1, hP.2⟩
                                          · ftactic =>
                                            apply wp_peel_fwd1_c; intro Jbwv hJbwv
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                have hKBwv : slotKind ws2 itBv.toNat = stepKBwv :=
                                                  slotKind_of_sw64_w (by assumption) (by decide)
                                                have hCsLt : slotA0 ws2 itBv.toNat < ms :=
                                                  (hWf2.2 itBv.toNat hItLt
                                                    (by rw [hKBwv]; decide)).2.2.1 (by simp [hKBwv])
                                                apply wp_load_slot (f := 3) hm2 hItLt (by decide)
                                                sym => fsteps_nogrp; ftactic =>
                                                have hCsEq : (BitVec.setWidth 64
                                                    (ws2.getD (8 * itBv.toNat + 3) 0#32)).toNat =
                                                    slotA0 ws2 itBv.toNat := bv32_zext64_toNat_sv _
                                                apply wp_call_stepv_check_shell hShell
                                                  (by rw [hCsEq]; exact hCsLt) hWf2 hMemo2 hm2
                                                intro rsh err3 ws3 m3 hrsh hSc23 hMemo3 hShOk hm3
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    exact hQ 0#64 err3 ws3 m3 (Or.inl rfl)
                                                      (sameCore_trans hSc2 hSc23)
                                                      (fun h => by cases h) hm3
                                                  · ftactic =>
                                                    have hr1 : rsh = 1#64 :=
                                                      hrsh.resolve_left (by assumption)
                                                    have hWf3 :=
                                                      sameCore_preserves_slotsWf hSc23 hWf2
                                                    have hKBwv3 : slotKind ws3 itBv.toNat =
                                                        stepKBwv :=
                                                      (hSc23.2.2 itBv.toNat hItLt).1.symm.trans
                                                        hKBwv
                                                    apply wp_call_stepv_check_bwv_voids hBwv hItLt
                                                      hKBwv3 hWf3 hMemo3 hm3
                                                    intro rbw err4 ws4 m4 hrbw hSc34 hMemo4 hBwOk
                                                      hm4
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                        exact hQ 0#64 err4 ws4 m4 (Or.inl rfl)
                                                          (sameCore_trans
                                                            (sameCore_trans hSc2 hSc23) hSc34)
                                                          (fun h => by cases h) hm4
                                                      · ftactic =>
                                                        have hrb1 : rbw = 1#64 :=
                                                          hrbw.resolve_left (by assumption)
                                                        have hP := absr_push_bwv hItLt hKBwv
                                                          hCsEq hSc23 hSc34 hItsOk
                                                          (hShOk hr1) (hBwOk hrb1)
                                                        exact hJbwv 1 _ (hJit (1, ()) _
                                                          ⟨err4, ws4, hm4,
                                                           sameCore_trans hSc12
                                                             (sameCore_trans hSc23 hSc34),
                                                           hMemo4, hP.1, hP.2⟩)
                                              · ftactic =>
                                                apply wp_peel_fwd1_c; intro Jmp hJmp
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    have hKMp : slotKind ws2 itBv.toNat =
                                                        stepKMapped :=
                                                      slotKind_of_sw64_w (by assumption) (by decide)
                                                    have hRmLt : slotA0 ws2 itBv.toNat < ms :=
                                                      (hWf2.2 itBv.toNat hItLt
                                                        (by rw [hKMp]; decide)).2.2.1
                                                        (by simp [hKMp])
                                                    apply wp_load_slot (f := 3) hm2 hItLt
                                                      (by decide)
                                                    sym => fsteps_nogrp; ftactic =>
                                                    have hRmEq : (BitVec.setWidth 64 (ws2.getD
                                                        (8 * itBv.toNat + 3) 0#32)).toNat =
                                                        slotA0 ws2 itBv.toNat :=
                                                      bv32_zext64_toNat_sv _
                                                    apply wp_join_group (ts := [])
                                                      (P := fun () mle =>
                                                        (StepVStateAt descPtr bufPtr slotsPtr raw ms
                                                          flags err2 ws2 ⋆ R) mle)
                                                    · intro _ _ mle hmle
                                                      try dsimp only [Blocks.get]
                                                      sym => fsteps_nogrp; ftactic =>
                                                      apply wp_store_err_imm hmle; intro hmE
                                                      exact hQ 0#64 _ ws2 _ (Or.inl rfl) hSc2
                                                        (fun h => by cases h) hmE
                                                    · intro _ _
                                                      sym => fsteps_nogrp; ftactic =>
                                                      apply wp_load_slot0 hm2
                                                        (by rw [hRmEq]; exact hRmLt)
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => exact hm2
                                                        · ftactic =>
                                                          have hRmK : slotKind ws2 (slotA0 ws2
                                                            itBv.toNat) = stepKRepmap :=
                                                            slotKind_of_mod64 (k := stepKRepmap)
                                                              (by assumption) (by decide)
                                                          have hTgLt : slotA1 ws2 (slotA0 ws2
                                                            itBv.toNat) < ms :=
                                                            (hWf2.2 _ hRmLt
                                                              (by rw [hRmK]; decide)).2.2.2.1
                                                              (by simp [hRmK])
                                                          apply wp_load_slot (f := 4) hm2
                                                            (by rw [hRmEq]; exact hRmLt) (by decide)
                                                          sym => fsteps_nogrp; ftactic =>
                                                          have hTgEq : (BitVec.setWidth 64
                                                              (ws2.getD (8 * (BitVec.setWidth 64
                                                                (ws2.getD (8 * itBv.toNat + 3)
                                                                  0#32)).toNat + 4) 0#32)).toNat =
                                                              slotA1 ws2 (slotA0 ws2 itBv.toNat) :=
                                                            by rw [bv32_zext64_toNat_sv, hRmEq]; rfl
                                                          apply wp_load_slot0 hm2 (by
                                                            rw [hTgEq]; exact hTgLt)
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic => exact hm2
                                                            · ftactic =>
                                                              have hTgK : slotKind ws2 (slotA1 ws2
                                                                (slotA0 ws2 itBv.toNat)) =
                                                                stepKAbsr :=
                                                                slotKind_of_mod64_nested_w
                                                                  (k := stepKAbsr) (by assumption)
                                                                  (by decide)
                                                              have hP := absr_push_mapped
                                                                hItLt hKMp hRmLt hRmK
                                                                hTgLt hTgK hItsOk
                                                              exact hJmp 1 _ (hJbwv 1 _
                                                                (hJit (1, ()) _
                                                                  ⟨err2, ws2, hm2, hSc12, hMemo2,
                                                                   hP.1, hP.2⟩))
                                                  · ftactic =>
                                                    apply wp_store_err_imm hm2; intro hmE
                                                    exact hQ 0#64 _ ws2 _ (Or.inl rfl) hSc2
                                                      (fun h => by cases h) hmE
                                                  · ftactic =>
                                                    have hKAx : slotKind ws2 itBv.toNat =
                                                        stepKAx2 :=
                                                      slotKind_of_sw64_w (by assumption) (by decide)
                                                    have hP := absr_push_ax2 hItLt hKAx
                                                      hHasSol hItsOk
                                                    exact hJmp hasSol _ (hJbwv hasSol _
                                                      (hJit (hasSol, ()) _
                                                        ⟨err2, ws2, hm2, hSc12, hMemo2,
                                                         hP.1, hP.2⟩))
                              · ftactic =>
                                apply wp_store_err_imm hm2; intro hmE
                                exact hQ 0#64 _ ws2 _ (Or.inl rfl) hSc2 (fun h => by cases h) hmE
                              · ftactic =>
                                rcases hHasSol (by assumption) with ⟨hLenI, hExI⟩
                                exact hJabsr PUnit.unit _ (hJ2 sdrL _ (hJrt (sdrL, ()) _
                                  ⟨err2, ws2, hm2, hSc2, hMemo2,
                                   roots_absr_done_step hidLt hKAb hSc12 hCtxLt hCtxK hPref1
                                     hLenI hExI hItsOk⟩))
                    · ftactic =>
                      have hNeAb : slotKind ws1 id.toNat ≠ stepKAbsr := by
                        have h : BitVec.setWidth 64 (ws1.getD (8 * id.toNat) 0#32) ≠
                            (4 : BitVec 64) := by assumption
                        intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [hKEq, heq]; rfl
                      exact hJabsr PUnit.unit _ (hJ2 sdrL _ (hJrt (sdrL, ()) _
                        ⟨err1, ws1, hm1, hSc1, hMemo1,
                         roots_other_step hNeApd hNeSdr hNeAb hPref1⟩))
      · ftactic =>
        apply wp_store_err_imm hm1; intro hmE
        exact hQ 0#64 _ ws1 _ (Or.inl rfl) hSc1 (fun h => by cases h) hmE
      · ftactic =>
        have hIdEq : id.toNat = ms :=
          Nat.le_antisymm hIdLe (Nat.le_of_not_lt (by rw [← hMsEq]; assumption))
        rcases hPref1 with ⟨hSdrW, hApdAll, hSdrAll, hAbsrAll⟩
        exact hQ 1#64 err1 ws1 _ (Or.inr rfl) hSc1
          (fun _ => ⟨hSdrW (by assumption),
            fun j hj1 hj2 => hApdAll j hj1 (hIdEq ▸ hj2),
            fun j hj1 hj2 => hSdrAll j hj1 (hIdEq ▸ hj2),
            fun j hj1 hj2 => hAbsrAll j hj1 (hIdEq ▸ hj2)⟩) hm1

/-- 31. `brep_step_verify_bytes_wp`: top-level fail-closed `.step`-on-disk validator proof! -/
public theorem brep_step_verify_bytes_wp (Γ : Env)
    (hHdr : Γ.Has "brep_stepv_check_header" brepStepvCheckHeaderSpec)
    (hPass1 : Γ.Has "brep_stepv_pass1_index" brepStepvPass1IndexSpec)
    (hRefs : Γ.Has "brep_stepv_check_all_refs" brepStepvCheckAllRefsSpec)
    (hRoots : Γ.Has "brep_stepv_check_roots" brepStepvCheckRootsSpec) :
    ∀ xs m Q X, brepStepVerifyBytesSpec xs m Q X →
      Func.wp Γ brep_step_verify_bytes.body xs m Q X := by
  dsimp [brep_step_verify_bytes]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, lenIn, msIn, flags, errCode, ws, R,
     hLen64, hMs64, hFl64, hErr64, hValid, hm, hQ⟩
  dsimp only [Func.wp, brep_step_verify_bytes_body]
  sym =>
    fsteps
    · ftactic =>
      exact hQ 6#64 1 ws _ (Or.inr (Or.inr rfl)) rfl (fun h => by cases h)
        (by have h := ‹(cell64 descPtr bufPtr ⋆ _) (Mem.storeInt _ (descPtr + 40#64) 8 _)›; fperm h)
    · ftactic =>
      exact hQ 6#64 1 ws _ (Or.inr (Or.inr rfl)) rfl (fun h => by cases h)
        (by have h := ‹(cell64 descPtr bufPtr ⋆ _) (Mem.storeInt _ (descPtr + 40#64) 8 _)›; fperm h)
    · ftactic =>
      exact hQ 6#64 1 ws _ (Or.inr (Or.inr rfl)) rfl (fun h => by cases h)
        (by have h := ‹(cell64 descPtr bufPtr ⋆ _) (Mem.storeInt _ (descPtr + 40#64) 8 _)›; fperm h)
    · ftactic =>
      exact hQ 6#64 1 ws _ (Or.inr (Or.inr rfl)) rfl (fun h => by cases h)
        (by have h := ‹(cell64 descPtr bufPtr ⋆ _) (Mem.storeInt _ (descPtr + 40#64) 8 _)›; fperm h)
    · ftactic =>
      have hLenToN := bv64_ofNat_toNat_sv hLen64
      have hMsToN := bv64_ofNat_toNat_sv hMs64
      have hBndLen1 : 40 ≤ lenIn := by
        have h : ¬ (BitVec.ofNat 64 lenIn).toNat < (40 : BitVec 64).toNat := by assumption
        rw [hLenToN] at h; exact Nat.le_of_not_lt h
      have hBndLen2 : lenIn ≤ stepVMaxLen := by
        have h : ¬ (BitVec.ofNat 64 stepVMaxLen).toNat < (BitVec.ofNat 64 lenIn).toNat := by
          assumption
        rw [hLenToN, show (BitVec.ofNat 64 stepVMaxLen).toNat = stepVMaxLen by decide] at h
        exact Nat.le_of_not_lt h
      have hBndMs1 : 2 ≤ msIn := by
        have h : ¬ (BitVec.ofNat 64 msIn).toNat < (2 : BitVec 64).toNat := by assumption
        rw [hMsToN] at h; exact Nat.le_of_not_lt h
      have hBndMs2 : msIn ≤ stepVMaxSlots := by
        have h : ¬ (BitVec.ofNat 64 stepVMaxSlots).toNat < (BitVec.ofNat 64 msIn).toNat := by
          assumption
        rw [hMsToN, show (BitVec.ofNat 64 stepVMaxSlots).toNat = stepVMaxSlots by decide] at h
        exact Nat.le_of_not_lt h
      have ⟨hRawLen, hWsLen⟩ := hValid ⟨hBndLen1, hBndLen2, hBndMs1, hBndMs2⟩
      have hState0 : (StepVStateAt descPtr bufPtr slotsPtr raw msIn flags 0 ws ⋆ R)
          (Mem.storeInt m (descPtr + 40#64) 8 (0#64).toInt) := by
        have hm0 := ‹(cell64 descPtr bufPtr ⋆ _) (Mem.storeInt m (descPtr + 40#64) 8 (0#64).toInt)›
        have hm0' : ((cell64 descPtr bufPtr ⋆
            cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
            cell64 (descPtr + 16#64) slotsPtr ⋆
            cell64 (descPtr + 24#64) (BitVec.ofNat 64 msIn) ⋆
            cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
            cell64 (descPtr + 40#64) (BitVec.ofNat 64 0) ⋆
            array (t := i32) slotsPtr ws ⋆ StepVBufAt bufPtr raw) ⋆ R)
            (Mem.storeInt m (descPtr + 40#64) 8 (0#64).toInt) := by
          rw [hRawLen]; fperm hm0
        exact sep_mono (fun _ hx => ⟨hRawLen ▸ hBndLen2, hBndMs2, hWsLen, hFl64, by decide, hx⟩)
          hm0'
      have unpackState : ∀ {e' : Nat} {ws' : List (BitVec 32)} {m' : Mem 64},
          (StepVStateAt descPtr bufPtr slotsPtr raw msIn flags e' ws' ⋆ R) m' →
          ws'.length = ws.length ∧
          (cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 lenIn) ⋆
           cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 msIn) ⋆
           cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
           cell64 (descPtr + 40#64) (BitVec.ofNat 64 e') ⋆
           array (t := i32) slotsPtr ws' ⋆ StepVBufAt bufPtr raw ⋆ R) m' := by
        intro e' ws' m' hmS
        have hL := (stepv_state_props hmS).2.2.1
        refine ⟨hL.trans hWsLen.symm, ?_⟩
        obtain ⟨m1, m2, hd, hu, ⟨_, _, _, _, _, hsep⟩, hm2⟩ := sep_iff.mp hmS
        have h1 : ((cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 lenIn) ⋆
            cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 msIn) ⋆
            cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
            cell64 (descPtr + 40#64) (BitVec.ofNat 64 e') ⋆
            array (t := i32) slotsPtr ws' ⋆ StepVBufAt bufPtr raw) ⋆ R) m' :=
          sep_iff.mpr ⟨m1, m2, hd, hu, hRawLen ▸ hsep, hm2⟩
        fperm h1
      obtain ⟨RBuf0, hBufR0⟩ := stepv_state_as_buf hState0
      apply wp_call_stepv_check_header hHdr (by rw [hLenToN, hRawLen]) hBufR0
      intro dataPos hDataPos
      sym =>
        fsteps_nogrp
        · ftactic =>
          apply wp_store_err_imm hState0; intro hmE
          sym => fsteps_nogrp; ftactic =>
            have ⟨hL, hU⟩ := unpackState hmE
            exact hQ 6#64 _ ws _ (Or.inr (Or.inr rfl)) hL (fun h => by cases h) hU
        · ftactic =>
          rcases hDataPos with hE | hHdrOk
          · exact absurd hE (by assumption)
          · dsimp only [Arg.val] at hHdrOk
            rw [bv64_ofNat_toNat_sv hFl64] at hHdrOk
            apply wp_call_stepv_pass1_index hPass1 hHdrOk.1 hBndMs1 hState0
            intro rc1 err1 ws1 m1 hrc1 hPass1Ok hm1
            sym =>
              fsteps_nogrp
              · ftactic =>
                have ⟨hL, hU⟩ := unpackState hm1
                exact hQ rc1 err1 ws1 m1 hrc1 hL (fun h => absurd h (by assumption)) hU
              · ftactic =>
                have ⟨hP1, hAux0⟩ := hPass1Ok (by assumption)
                apply wp_call_stepv_check_all_refs hRefs hBndMs1 hP1.1 hm1
                intro rRef err2 m2 hrRef hRefsOk hm2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have ⟨hL, hU⟩ := unpackState hm2
                    exact hQ 6#64 err2 ws1 m2 (Or.inr (Or.inr rfl)) hL
                      (fun h => by cases h) hU
                  · ftactic =>
                    have hAR := hRefsOk (hrRef.resolve_left (by assumption))
                    apply wp_call_stepv_check_roots hRoots hBndMs1 hP1.1
                      (stepVShellMemoOk_of_aux1_zero hAux0) hm2
                    intro rRt err3 ws3 m3 hrRt hSc13 hRootsOk hm3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have ⟨hL, hU⟩ := unpackState hm3
                        exact hQ 6#64 err3 ws3 m3 (Or.inr (Or.inr rfl)) hL
                          (fun h => by cases h) hU
                      · ftactic =>
                        have hRt := hRootsOk (hrRt.resolve_left (by assumption))
                        have ⟨hL, hU⟩ := unpackState hm3
                        exact hQ 1#64 err3 ws3 m3 (Or.inl rfl) hL
                          (fun _ => ⟨hRawLen ▸ hBndLen1, hRawLen ▸ hBndLen2, hBndMs1, hBndMs2,
                            ⟨dataPos.toNat, hHdrOk⟩,
                            sameCore_preserves_pass1Ok hSc13 hP1,
                            sameCore_preserves_allRefsOk hSc13 hAR, hRt⟩) hU

private theorem has_of_own {Γ : Env} (hOwn : Env.Sat Γ brepStepVerifySpecs)
    {nm : String} {as rs : List Ty} {sp : Spec as rs}
    (hMem : ({ name := nm, as := as, rs := rs, spec := sp } : SpecEntry) ∈ brepStepVerifySpecs)
    (hXF : sp.XFree) : Γ.Has nm sp :=
  hOwn.has (e := ⟨nm, as, rs, sp, false⟩) hMem hXF

/-- Closed `31`-function `TableImpl` segment certificate for `brepStepVerify_fns` against
`brepStepVerifySpecs` (`<= std3`, `0` `sorry`). -/
public theorem brepStepVerifySegCert (Γ : Env)
    (_hExt : Env.Sat Γ [])
    (hOwn : Env.Sat Γ brepStepVerifySpecs) :
    TableImpl Γ brepStepVerify_fns brepStepVerifySpecs := by
  have hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hU64End : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hU64Val : Γ.Has "brep_stepv_u64_val" brepStepvU64ValSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hSkipStr : Γ.Has "brep_stepv_skip_str" brepStepvSkipStrSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hReal : Γ.Has "brep_stepv_real_info" brepStepvRealInfoSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hBool : Γ.Has "brep_stepv_bool_info" brepStepvBoolInfoSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hCmpLex : Γ.Has "brep_stepv_cmp_lex" brepStepvCmpLexSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hPackKw : Γ.Has "brep_stepv_pack_kw" brepStepvPackKwSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hKwEnd : Γ.Has "brep_stepv_kw_end" brepStepvKwEndSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hClsTopo : Γ.Has "brep_stepv_classify_topo" brepStepvClassifyTopoSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hClsGeom : Γ.Has "brep_stepv_classify_geom" brepStepvClassifyGeomSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hPosR : Γ.Has "brep_stepv_check_pos_reals" brepStepvCheckPosRealsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hScanCx : Γ.Has "brep_stepv_scan_complex" brepStepvScanComplexSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hSchema : Γ.Has "brep_stepv_check_schema_str" brepStepvCheckSchemaStrSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hHdr : Γ.Has "brep_stepv_check_header" brepStepvCheckHeaderSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hNameC : Γ.Has "brep_stepv_skip_name_comma" brepStepvSkipNameCommaSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hGeomF : Γ.Has "brep_stepv_parse_geom_fields" brepStepvParseGeomFieldsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hTopoF : Γ.Has "brep_stepv_parse_topo_fields" brepStepvParseTopoFieldsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hRootF : Γ.Has "brep_stepv_parse_root_fields" brepStepvParseRootFieldsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hPass1 : Γ.Has "brep_stepv_pass1_index" brepStepvPass1IndexSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hAllRefs : Γ.Has "brep_stepv_check_all_refs" brepStepvCheckAllRefsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hEdgeCrv : Γ.Has "brep_stepv_check_edge_crv" brepStepvCheckEdgeCrvSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hEdgeLoop : Γ.Has "brep_stepv_check_edge_loop" brepStepvCheckEdgeLoopSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hFace : Γ.Has "brep_stepv_check_face" brepStepvCheckFaceSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hShell : Γ.Has "brep_stepv_check_shell" brepStepvCheckShellSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hBwv : Γ.Has "brep_stepv_check_bwv_voids" brepStepvCheckBwvVoidsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  have hRoots : Γ.Has "brep_stepv_check_roots" brepStepvCheckRootsSpec :=
    has_of_own hOwn (by simp [brepStepVerifySpecs]) (by xfree)
  simp only [TableImpl, brepStepVerify_fns, brepStepVerifySpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_skip_ws_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_match_chunk_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_u64_end_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_u64_val_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_skip_str_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_real_info_wp Γ hU64End hU64Val⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_bool_info_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_cmp_lex_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_pack_kw_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_kw_end_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_skip_parens_wp Γ hSkipStr hSkipWs⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_classify_topo_wp Γ hPackKw⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_classify_geom_wp Γ hPackKw⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_pos_reals_wp Γ hSkipWs hReal⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_scan_complex_wp Γ hSkipWs hKwEnd hCmpLex hSkipPar hPackKw hPosR⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_schema_str_wp Γ hChunk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_header_wp Γ hSkipWs hChunk hSkipPar hSkipStr hSchema hKwEnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_skip_name_comma_wp Γ hSkipWs hSkipStr hChunk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_parse_ref_wp Γ hSkipWs hU64End hU64Val⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_parse_geom_fields_wp Γ hSkipWs hChunk hReal hBool hNameC hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_parse_topo_fields_wp Γ hSkipWs hChunk hBool hSkipPar hNameC hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_parse_root_fields_wp Γ hSkipWs hChunk hU64End hBool hKwEnd hSkipPar
      hNameC hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_pass1_index_wp Γ hSkipWs hChunk hU64End hU64Val hKwEnd hSkipPar
      hClsTopo hClsGeom hScanCx hGeomF hTopoF hRootF⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_all_refs_wp Γ hSkipWs hU64End hU64Val hSkipStr⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_edge_crv_wp Γ hSkipWs hRef⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_edge_loop_wp Γ hSkipWs hRef hEdgeCrv⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_face_wp Γ hSkipWs hRef hEdgeLoop⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_shell_wp Γ hSkipWs hRef hFace⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_bwv_voids_wp Γ hSkipWs hRef hShell⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stepv_check_roots_wp Γ hSkipWs hRef hShell hBwv⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_step_verify_bytes_wp Γ hHdr hPass1 hAllRefs hRoots⟩,
    trivial⟩

#assert_std3 wp_call_stepv_check_shell
#assert_std3 wp_call_stepv_check_bwv_voids
#assert_std3 wp_call_stepv_check_roots
#assert_std3 brep_stepv_check_shell_wp
#assert_std3 brep_stepv_check_bwv_voids_wp
#assert_std3 brep_stepv_check_roots_wp
#assert_std3 brep_step_verify_bytes_wp
#assert_std3 brepStepVerifySegCert

end LeanQbe.T.Examples.BRep.Proofs
