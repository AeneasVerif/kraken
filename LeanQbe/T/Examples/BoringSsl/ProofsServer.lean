/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.WireTransport
public import LeanQbe.T.Examples.BoringSsl.ServerHandshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.ProofsCore
public import LeanQbe.T.Examples.BoringSsl.ProofsHandshake
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Native.Std3Guard

/-!
# Server FSM, Wire Transport & SmoothCTAlloc Facade (`ProofsServer`)

Thin FrameCalc V2.9 facade (`<= std3`, `0` ISA imports, `0` legacy C191 casts)
re-exporting the server/key-schedule CT and `Func.IsSmoothCTAlloc` proofs from `Proofs.Ct` and
providing concise FrameCalc V2.9 absorbing dead-state WPs for `bssl_tls13_server_protocol_method`,
`bssl_tls13_app_send_record`, `bssl_tls13_server_fin_step`, and `bssl_tls13_server_step`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.ProofsServer

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.ServerHandshake
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.ProofsCore
open LeanQbe.T.Examples.BoringSsl.ProofsHandshake
open scoped LeanQbe.T.FC

public section

/-! ## 1. Re-Exports from `Proofs.Ct` (Server CT & Multi-`stackalloc` `SmoothCTAlloc`) -/

export LeanQbe.T.Examples.BoringSsl.Proofs.Ct (
  bssl_tls13_server_protocol_method_ct
  hsExpandEmptyLeak bssl_hs_expand_empty_smooth_ct_alloc
  hsDeriveSecretLeak bssl_hs_derive_secret_smooth_ct_alloc
  hsHkdfExtractLeak bssl_hs_hkdf_extract_smooth_ct_alloc
  bssl_tls13_fail_closed_ct
  bssl_hs_expand_empty_smooth_ct_nonvacuous
  bssl_hs_derive_secret_smooth_ct_nonvacuous
  bssl_hs_hkdf_extract_smooth_ct_nonvacuous
  bssl_obs_ct_nonvacuous bssl_fail_closed_ct_nonvacuous)

/-! ## 2. Server Method Table & Fail-Closed Absorbing Dead-State WPs (FrameCalc V2.9) -/

/-- `bssl_tls13_server_protocol_method()` resolves `"k_bssl_tls13_server_method__ro_bytes"`
(`40` B `.data.rel.ro` `SSL_PROTOCOL_METHOD`) from `RoState` (`Func.wpRoInd`). -/
public theorem bssl_tls13_server_protocol_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (hp : ro.addr "k_bssl_tls13_server_method__ro_bytes" = some p)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_protocol_method_body () m Q X :=
  ⟨p, hp, hQ⟩

/-- `bssl_tls13_app_send_record` fails closed (`-80#32`, zeroing `*out_len`) whenever
`hs->dead ≠ 0#8` (`Func.wpRoInd`). -/
public theorem bssl_tls13_app_send_record_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 outLenPtr oldLen ⋆ (Eq (hs.At hsPtr) ⋆ R)) m)
    (hdead : hs.dead ≠ 0#8) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (cell64 outLenPtr 0#64 ⋆ (Eq (hs.At hsPtr) ⋆ R)) m' →
      Q (-BitVec.ofInt 32 80, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hd32 : BitVec.setWidth 32 hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hdead
  dsimp only [Func.wpRoInd, bssl_tls13_app_send_record_body]
  sym => fsteps; all_goals tactic => first | exact absurd ‹_› hd32 | fperm

/-- `bssl_tls13_server_fin_step` fails closed (`-80#32`, zeroing `*out_len` and clearing
`hs->wait`) whenever `hs->dead ≠ 0#8` (`Func.wpRoInd`). -/
public theorem bssl_tls13_server_fin_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 outLenPtr oldLen ⋆ (Eq (hs.At hsPtr) ⋆ R)) m)
    (hdead : hs.dead ≠ 0#8) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (cell64 outLenPtr 0#64 ⋆ (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ R)) m' →
      Q (-BitVec.ofInt 32 80, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hd32 : BitVec.setWidth 32 hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hdead
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  sym => fsteps; all_goals tactic => first | exact absurd ‹_› hd32 | fperm

/-- `bssl_tls13_server_step` fails closed (`-80#32`, zeroing `*out_len` and clearing `hs->wait`)
whenever the embedded `SSL_HANDSHAKE` has `dead ≠ 0#8` (`Func.wpRoInd`). -/
public theorem bssl_tls13_server_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 outLenPtr oldLen ⋆ (Eq (hs.At ctxPtr) ⋆ R)) m)
    (hdead : hs.dead ≠ 0#8) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (cell64 outLenPtr 0#64 ⋆ (Eq ((hs.set_wait 0#32).At ctxPtr) ⋆ R)) m' →
      Q (-BitVec.ofInt 32 80, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hd32 : BitVec.setWidth 32 hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hdead
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  sym => fsteps; all_goals tactic => first | exact absurd ‹_› hd32 | fperm

/-! ## 3. Concrete Non-Vacuous Witnesses & `#assert_std3` Audits -/

/-- Non-vacuous witness: `bssl_tls13_server_protocol_method` resolves
`"k_bssl_tls13_server_method__ro_bytes"` (`40` B) at `0x92000#64`. -/
public theorem bssl_srv_method_nonvacuous :
    let ro : RoState :=
      { addr := fun s =>
          if s = "k_bssl_tls13_server_method__ro_bytes" then some 0x92000#64 else none
        mem := ∅
        codeAddr := fun _ => none }
    Func.wpRoInd ro (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
      bssl_tls13_server_protocol_method_body () ∅ (fun r m' => r.1 = 0x92000#64 ∧ m' = ∅)
      (fun _ _ _ _ => False) := by
  intro ro
  exact bssl_tls13_server_protocol_method_wp ro _ _ 0x92000#64 rfl ∅ _ _ ⟨rfl, rfl⟩

/-- Non-vacuous witness: `bssl_tls13_server_fin_step` and `bssl_tls13_app_send_record` fail
closed with `-80#32` (`-BSSL_AD_INTERNAL_ERROR`) on dead state (`dead = 1#8`) and zero `*out_len`.
-/
public theorem bssl_srv_wire_dead_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hs : SSL_HANDSHAKE) (hdead : hs.dead = 1#8)
    (m : Mem 64) (hm : (cell64 0x74000#64 99#64 ⋆ (Eq (hs.At 0x70000#64) ⋆ emp)) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (0x70000#64, 0x71000#64, 16#64, 0x72000#64, 0x74000#64, ()) m
      (fun r _ => r.1 = -BitVec.ofInt 32 80) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body
      (0x70000#64, 0x71000#64, 16#64, 0x72000#64, 0x74000#64, ()) m
      (fun r m' => r.1 = -BitVec.ofInt 32 80 ∧
        (cell64 0x74000#64 0#64 ⋆ (Eq (hs.At 0x70000#64) ⋆ emp)) m')
      (fun _ _ _ _ => False) :=
  ⟨bssl_tls13_server_fin_step_dead_wp ro Γ Ψ 0x70000#64 0x71000#64 16#64 0x72000#64
      0x74000#64 99#64 hs emp m hm (by simp [hdead]) _ _ (fun _ _ => rfl),
    bssl_tls13_app_send_record_dead_wp ro Γ Ψ 0x70000#64 0x71000#64 16#64 0x72000#64
      0x74000#64 99#64 hs emp m hm (by simp [hdead]) _ _ (fun _ hm' => ⟨rfl, hm'⟩)⟩

#assert_std3 bssl_tls13_server_protocol_method_wp
#assert_std3 bssl_tls13_server_protocol_method_ct
#assert_std3 bssl_tls13_app_send_record_dead_wp
#assert_std3 bssl_tls13_server_fin_step_dead_wp
#assert_std3 bssl_tls13_server_step_dead_wp
#assert_std3 bssl_hs_expand_empty_smooth_ct_alloc
#assert_std3 bssl_hs_derive_secret_smooth_ct_alloc
#assert_std3 bssl_hs_hkdf_extract_smooth_ct_alloc
#assert_std3 bssl_tls13_fail_closed_ct
#assert_std3 bssl_srv_method_nonvacuous
#assert_std3 bssl_srv_wire_dead_nonvacuous
#assert_std3 bssl_hs_expand_empty_smooth_ct_nonvacuous
#assert_std3 bssl_hs_derive_secret_smooth_ct_nonvacuous
#assert_std3 bssl_hs_hkdf_extract_smooth_ct_nonvacuous
#assert_std3 bssl_obs_ct_nonvacuous
#assert_std3 bssl_fail_closed_ct_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.ProofsServer
