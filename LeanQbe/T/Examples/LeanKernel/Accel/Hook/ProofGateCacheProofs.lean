/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 WPs for Read-Only `std3Clean` ProofGate Cache (`Accel/Hook/ProofGateCacheProofs`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats`) verification of all `3/3` functions in
`lkHookProofGateCache_fns` (`Accel/Hook/ProofGate.lean`):
1. `lk_ro_env_clean_lookup_wp`: strictly read-only linear probe on local `LkEnv *` enforcing
   `upstream_env == 0`, `(quot_init & 0x100u) != 0`, `(raw_st & 3) == 1`, and
   `(raw_st & 0x100000000) != 0` (`LK_ENTRY_STD3_CLEAN`).
2. `lk_ro_const_proof_fastpath_wp`: O(1) top-level `.const c []` fast path checking clean entry,
   `lparams == nil`, and `lk_ro_expr_eq(cinfo.type, expected_ty, wl)`.
3. `lk_ro_check_expr_std3_cached_wp`: cached `<= std3` proof gate with O(1) top-level `.const`
   shortcut, O(|h|) leaf-pruned BFS loop (`wp_while_record_mem`), and fail-closed fallback to
   `lk_ro_check_expr_std3` when `lk_env_ptr == 0`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCacheProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Accel.Hook.ProofGateCacheProofs leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lk_ro_env_clean_lookup_wp` -/

/-- Pure linear-probe CPS loop spec for `lk_ro_env_clean_lookup`. -/
@[expose] def lkRoEnvCleanProbeSpec (S_eq : Spec [i64, i64] [i32])
    (es cap nm h mask : BitVec 64) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Post [i64] → Prop
  | 0, _, _, m, K => K (0#64, ()) m
  | rem + 1, idx, step, m, K =>
    if step.ult cap = false then K (0#64, ()) m
    else
      let base := es + (idx <<< (5#64 : BitVec 64))
      ∃ (rawSt : BitVec 64) (Rst : Mem 64 → Prop),
        (cell64 (base + 24#64) rawSt ⋆ Rst) m ∧
        let st := rawSt &&& 3#64
        if st = 0#64 then K (0#64, ()) m
        else
          let kCont (m' : Mem 64) : Prop :=
            lkRoEnvCleanProbeSpec S_eq es cap nm h mask rem
              ((idx + 1#64) &&& mask) (step + 1#64) m' K
          if st = 1#64 then
            ∃ (eh : BitVec 64) (Rh : Mem 64 → Prop),
              (cell64 (base + 8#64) eh ⋆ Rh) m ∧
              if eh = h then
                ∃ (kn : BitVec 64) (Rk : Mem 64 → Prop),
                  (cell64 base kn ⋆ Rk) m ∧
                  let kMatch (m' : Mem 64) : Prop :=
                    if (rawSt &&& 0x0000000100000000#64) ≠ 0#64 then
                      ∃ (ci : BitVec 64) (Rc : Mem 64 → Prop),
                        (cell64 (base + 16#64) ci ⋆ Rc) m' ∧ K (ci, ()) m'
                    else K (0#64, ()) m'
                  if kn = nm then kMatch m
                  else lkCps S_eq (kn, nm, ()) (fun (eq, ()) m1 =>
                    if eq ≠ 0#32 then kMatch m1 else kCont m1) m
              else kCont m
          else kCont m

/-- Full CPS contract for `lk_ro_env_clean_lookup(lk_env_ptr, nm)`. -/
@[expose] def lkRoEnvCleanLookupSpec
    (S_hash : Spec [i64] [i64]) (S_eq : Spec [i64, i64] [i32]) :
    Spec [i64, i64] [i64] :=
  fun (envPtr, nm, ()) m Q _ =>
    if envPtr = 0#64 ∨ nm = 0#64 then Q (0#64, ()) m
    else ∃ (upEnv : BitVec 64) (Ru : Mem 64 → Prop),
      (cell64 (envPtr + 48#64) upEnv ⋆ Ru) m ∧
      if upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (qi : BitVec 32) (Rq : Mem 64 → Prop),
        (cell (t := i32) (envPtr + 32#64) qi ⋆ Rq) m ∧
        if (qi &&& 0x00000100#32) = 0#32 then Q (0#64, ()) m
        else ∃ (es cap : BitVec 64) (Re : Mem 64 → Prop),
          (cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ Re) m ∧
          if es = 0#64 ∨ cap = 0#64 ∨ (cap &&& (cap - 1#64)) ≠ 0#64 then Q (0#64, ()) m
          else lkCps S_hash (nm, ()) (fun (h, ()) m1 =>
            lkRoEnvCleanProbeSpec S_eq es cap nm h (cap - 1#64)
              cap.toNat (h &&& (cap - 1#64)) 0#64 m1 Q) m

theorem lk_ro_env_clean_lookup_wp (Γ : Env)
    {S_hash : Spec [i64] [i64]} {S_eq : Spec [i64, i64] [i32]}
    (hHaM : SpecMono S_hash) (hEqM : SpecMono S_eq)
    (hHash : Γ.Has "lk_ro_name_hash" S_hash) (hEq : Γ.Has "lk_ro_name_eq" S_eq) :
    ∀ xs m Q X, lkRoEnvCleanLookupSpec S_hash S_eq xs m Q X →
      Func.wp Γ lk_ro_env_clean_lookup.body xs m Q X := by
  dsimp [lk_ro_env_clean_lookup]; rintro ⟨envPtr, nm, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_ro_env_clean_lookup_body; dsimp only [lkRoEnvCleanLookupSpec] at h
  by_cases h0 : envPtr = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases he : envPtr = 0#64; · subst he; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h; have ⟨he0, hn0⟩ := not_or.mp h0
  rcases h with ⟨upEnv, Ru, hmu, hbr⟩
  by_cases hup : upEnv ≠ 0#64; · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr; have hup0 : upEnv = 0#64 := Classical.not_not.mp hup; subst hup0
  rcases hbr with ⟨qi, Rq, hmq, hbr2⟩
  by_cases hcv : (qi &&& 0x00000100#32) = 0#32; · rw [ite_eq_left hcv] at hbr2; sym => fsteps
  rw [ite_eq_right hcv] at hbr2
  rcases hbr2 with ⟨es, cap, Re, hme, hbr3⟩
  by_cases hbad : es = 0#64 ∨ cap = 0#64 ∨ (cap &&& (cap - 1#64)) ≠ 0#64
  · rw [ite_eq_left hbad] at hbr3
    by_cases hes : es = 0#64; · subst hes; sym => fsteps
    by_cases hcp : cap = 0#64; · subst hcp; sym => fsteps
    have hpow := (hbad.resolve_left hes).resolve_left hcp; sym => fsteps
  rw [ite_eq_right hbad] at hbr3
  have ⟨hes0, hrest⟩ := not_or.mp hbad
  have ⟨hcap0, hpowN⟩ := not_or.mp hrest
  have hpow : (cap &&& (cap - 1#64)) = 0#64 := Classical.not_not.mp hpowN
  clear h0 hup hbad hrest hpowN
  sym => fsteps; ftactic =>
    refine wp_call_m hHash hHaM hbr3 fun ⟨h, ⟨⟩⟩ m1 h1 => ?_
    clear hmu hmq hme Ru Rq Re
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s ml => s.2.toNat ≤ cap.toNat ∧
          lkRoEnvCleanProbeSpec S_eq es cap nm h (cap - 1#64)
            (cap.toNat - s.2.toNat) s.1 s.2 ml Q)
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL (h &&& (cap - 1#64), 0#64) m1 ⟨Nat.zero_le _, by simpa using h1⟩)
        fun _L ⟨idx, step⟩ ml ⟨hsle, hcur⟩ ih => ?_
      dsimp only [Blocks.get] at hsle hcur ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        rw [hrem] at hcur; unfold lkRoEnvCleanProbeSpec at hcur
        rw [ite_eq_right (by simp [hult])] at hcur
        rcases hcur with ⟨rawSt, Rst, hmst, hstBr⟩
        by_cases hst0 : (rawSt &&& 3#64) = 0#64
        · rw [ite_eq_left hst0] at hstBr; clear ih; sym => fsteps
        rw [ite_eq_right hst0] at hstBr
        have hGoCont : ∀ mc,
            lkRoEnvCleanProbeSpec S_eq es cap nm h (cap - 1#64)
              (cap.toNat - (step.toNat + 1)) ((idx + 1#64) &&& (cap - 1#64)) (step + 1#64) mc Q →
            _L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mc := fun mc hc =>
          ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64) mc
            (by dsimp only; rw [hs1]; omega)
            ⟨by dsimp only; rw [hs1]; omega, by dsimp only; rw [hs1]; exact hc⟩
        by_cases hst1 : (rawSt &&& 3#64) = 1#64
        · rw [ite_eq_left hst1] at hstBr
          rcases hstBr with ⟨eh, Rh, hmeh, hehBr⟩
          by_cases heh : eh = h
          · rw [ite_eq_left heh] at hehBr; subst heh
            rcases hehBr with ⟨kn, Rk, hmk, hknBr⟩
            by_cases hkn : kn = nm
            · rw [ite_eq_left hkn] at hknBr; subst hkn
              clear ih hGoCont
              by_cases hcl : (rawSt &&& 0x0000000100000000#64) ≠ 0#64
              · rw [ite_eq_left hcl] at hknBr; rcases hknBr with ⟨ci, Rc, hmc, hq⟩; sym => fsteps
              · rw [ite_eq_right hcl] at hknBr
                have hcl0 : (rawSt &&& 0x0000000100000000#64) = 0#64 := Classical.not_not.mp hcl
                sym => fsteps
            · rw [ite_eq_right hkn] at hknBr
              sym => fsteps; ftactic =>
                refine wp_call_m hEq hEqM hknBr fun ⟨eq, ⟨⟩⟩ m2 h2 => ?_
                dsimp only at h2 ⊢
                by_cases heq : eq ≠ 0#32
                · rw [ite_eq_left heq] at h2; clear ih hGoCont
                  by_cases hcl : (rawSt &&& 0x0000000100000000#64) ≠ 0#64
                  · rw [ite_eq_left hcl] at h2; rcases h2 with ⟨ci, Rc, hmc, hq⟩; sym => fsteps
                  · rw [ite_eq_right hcl] at h2
                    have hcl0 : (rawSt &&& 0x0000000100000000#64) = 0#64 := Classical.not_not.mp hcl
                    sym => fsteps
                · rw [ite_eq_right heq] at h2
                  have heq0 : eq = 0#32 := Classical.not_not.mp heq; subst heq0
                  have hnext := hGoCont m2 h2; clear ih hGoCont; sym => fsteps
          · rw [ite_eq_right heh] at hehBr
            have hnext := hGoCont ml hehBr; clear ih hGoCont; sym => fsteps
        · rw [ite_eq_right hst1] at hstBr
          have hnext := hGoCont ml hstBr; clear ih hGoCont; sym => fsteps
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        have hz : cap.toNat - step.toNat = 0 := by omega
        rw [hz] at hcur; unfold lkRoEnvCleanProbeSpec at hcur
        clear ih; sym => fsteps

/-! ## 2. `lk_ro_const_proof_fastpath_wp` -/

/-- Complete CPS contract for `lk_ro_const_proof_fastpath(lk_env_ptr, proof_o, expected_ty, wl)`. -/
@[expose] def lkRoConstProofFastpathSpec
    (S_isPtr : Spec [i64] [i32]) (S_tag : Spec [i64] [i32])
    (S_cget : Spec [i64, i32] [i64]) (S_clean : Spec [i64, i64] [i64])
    (S_exEq : Spec [i64, i64, i64] [i32]) : Spec [i64, i64, i64, i64] [i32] :=
  fun (envPtr, proofO, expTy, wl, ()) m Q _ =>
    if envPtr = 0#64 then Q (0#32, ()) m
    else lkCps S_isPtr (proofO, ()) (fun (ip, ()) m1 =>
      if ip = 0#32 ∨ expTy = 0#64 then Q (0#32, ()) m1
      else lkCps S_tag (proofO, ()) (fun (tg, ()) m2 =>
        if tg ≠ 4#32 then Q (0#32, ()) m2
        else lkCps S_cget (proofO, 1#32, ()) (fun (us, ()) m3 =>
          if us ≠ 1#64 then Q (0#32, ()) m3
          else lkCps S_cget (proofO, 0#32, ()) (fun (cnm, ()) m4 =>
            lkCps S_clean (envPtr, cnm, ()) (fun (ci, ()) m5 =>
              lkCps S_isPtr (ci, ()) (fun (ipc, ()) m6 =>
                if ipc = 0#32 then Q (0#32, ()) m6
                else lkCps S_cget (ci, 0#32, ()) (fun (v, ()) m7 =>
                  lkCps S_isPtr (v, ()) (fun (ipv, ()) m8 =>
                    if ipv = 0#32 then Q (0#32, ()) m8
                    else lkCps S_cget (v, 0#32, ()) (fun (cval, ()) m9 =>
                      lkCps S_isPtr (cval, ()) (fun (ipcv, ()) m10 =>
                        if ipcv = 0#32 then Q (0#32, ()) m10
                        else lkCps S_cget (cval, 1#32, ()) (fun (lps, ()) m11 =>
                          if lps ≠ 1#64 then Q (0#32, ()) m11
                          else lkCps S_cget (cval, 2#32, ()) (fun (cty, ()) m12 =>
                            lkCps S_exEq (cty, expTy, wl, ()) Q m12) m11) m10) m9) m8) m7) m6)
              m5) m4) m3) m2) m1) m

theorem lk_ro_const_proof_fastpath_wp (Γ : Env)
    {S_isPtr : Spec [i64] [i32]} {S_tag : Spec [i64] [i32]}
    {S_cget : Spec [i64, i32] [i64]} {S_clean : Spec [i64, i64] [i64]}
    {S_exEq : Spec [i64, i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hCgM : SpecMono S_cget)
    (hClM : SpecMono S_clean) (hEqM : SpecMono S_exEq)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTag : Γ.Has "lk_ro_obj_tag" S_tag)
    (hCget : Γ.Has "lk_ro_ctor_get" S_cget) (hClean : Γ.Has "lk_ro_env_clean_lookup" S_clean)
    (hExEq : Γ.Has "lk_ro_expr_eq" S_exEq) :
    ∀ xs m Q X, lkRoConstProofFastpathSpec S_isPtr S_tag S_cget S_clean S_exEq xs m Q X →
      Func.wp Γ lk_ro_const_proof_fastpath.body xs m Q X := by
  dsimp [lk_ro_const_proof_fastpath]; rintro ⟨envPtr, proofO, expTy, wl, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_ro_const_proof_fastpath_body; dsimp only [lkRoConstProofFastpathSpec] at h
  by_cases he : envPtr = 0#64; · rw [ite_eq_left he] at h; subst he; sym => fsteps
  rw [ite_eq_right he] at h; sym => fsteps; ftactic =>
    refine wp_call_m hIsPtr hIpM h fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases h1b : ip = 0#32 ∨ expTy = 0#64
    · rw [ite_eq_left h1b] at h1
      rcases h1b with rfl | rfl
      · sym => fsteps
      · by_cases hip : ip = 0#32; · subst hip; sym => fsteps
        sym => fsteps
    rw [ite_eq_right h1b] at h1; have ⟨hip, hex⟩ := not_or.mp h1b
    sym => fsteps; ftactic =>
      refine wp_call_m hTag hTgM h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases htg : tg ≠ 4#32; · rw [ite_eq_left htg] at h2; sym => fsteps
      rw [ite_eq_right htg] at h2; have ht4 : tg = 4#32 := Classical.not_not.mp htg; subst ht4
      sym => fsteps; ftactic =>
        refine wp_call_m hCget hCgM h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_
        dsimp only at h3 ⊢
        by_cases hus : us ≠ 1#64; · rw [ite_eq_left hus] at h3; sym => fsteps
        rw [ite_eq_right hus] at h3; have hu1 : us = 1#64 := Classical.not_not.mp hus; subst hu1
        sym => fsteps; ftactic =>
          refine wp_call_m hCget hCgM h3 fun ⟨cnm, ⟨⟩⟩ m4 h4 => ?_
          sym => fsteps; ftactic =>
            refine wp_call_m hClean hClM h4 fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_
            sym => fsteps; ftactic =>
              refine wp_call_m hIsPtr hIpM h5 fun ⟨ipc, ⟨⟩⟩ m6 h6 => ?_
              dsimp only at h6 ⊢
              by_cases hipc : ipc = 0#32; · rw [ite_eq_left hipc] at h6; subst hipc; sym => fsteps
              rw [ite_eq_right hipc] at h6; sym => fsteps; ftactic =>
                refine wp_call_m hCget hCgM h6 fun ⟨v, ⟨⟩⟩ m7 h7 => ?_
                sym => fsteps; ftactic =>
                  refine wp_call_m hIsPtr hIpM h7 fun ⟨ipv, ⟨⟩⟩ m8 h8 => ?_
                  dsimp only at h8 ⊢
                  by_cases hipv : ipv = 0#32
                  · rw [ite_eq_left hipv] at h8; subst hipv; sym => fsteps
                  rw [ite_eq_right hipv] at h8; sym => fsteps; ftactic =>
                    refine wp_call_m hCget hCgM h8 fun ⟨cval, ⟨⟩⟩ m9 h9 => ?_
                    sym => fsteps; ftactic =>
                      refine wp_call_m hIsPtr hIpM h9 fun ⟨ipcv, ⟨⟩⟩ m10 h10 => ?_
                      dsimp only at h10 ⊢
                      by_cases hipcv : ipcv = 0#32
                      · rw [ite_eq_left hipcv] at h10; subst hipcv; sym => fsteps
                      rw [ite_eq_right hipcv] at h10; sym => fsteps; ftactic =>
                        refine wp_call_m hCget hCgM h10 fun ⟨lps, ⟨⟩⟩ m11 h11 => ?_
                        dsimp only at h11 ⊢
                        by_cases hlps : lps ≠ 1#64; · rw [ite_eq_left hlps] at h11; sym => fsteps
                        rw [ite_eq_right hlps] at h11
                        have hl1 : lps = 1#64 := Classical.not_not.mp hlps; subst hl1
                        sym => fsteps; ftactic =>
                          refine wp_call_m hCget hCgM h11 fun ⟨cty, ⟨⟩⟩ m12 h12 => ?_
                          sym => fsteps; ftactic =>
                            exact wp_call_m hExEq hEqM h12 fun _ _ hq => by sym => fsteps

/-! ## 3. `lk_ro_check_expr_std3_cached_wp` (O(1) Const Shortcut + Leaf-Pruned BFS + Fallback) -/

/-- Bundled callee specs for `lk_ro_check_expr_std3_cached`. -/
structure LkRoCachedStd3Specs where
  S_fb     : Spec [i64, i64, i64] [i32]
  S_isPtr  : Spec [i64] [i32]
  S_isGnd  : Spec [i64] [i32]
  S_tag    : Spec [i64] [i32]
  S_cget   : Spec [i64, i32] [i64]
  S_clean  : Spec [i64, i64] [i64]
  S_scan   : Spec [i64, i64, i64] [i64]
  S_find   : Spec [i64, i64, i64, i64] [i64]
  S_safe   : Spec [i64] [i32]
  S_std3Ax : Spec [i64] [i32]
  S_stdQ   : Spec [i64] [i32]
  S_enq    : Spec [i64, i64, i64, i64] [i32]
  S_push   : Spec [i64, i64, i64, i64] [i32]

structure LkRoCachedStd3EnvOk (Γ : Env) (D : LkRoCachedStd3Specs) : Prop where
  hFbM : SpecMono D.S_fb
  hIpM : SpecMono D.S_isPtr
  hIgM : SpecMono D.S_isGnd
  hTgM : SpecMono D.S_tag
  hCgM : SpecMono D.S_cget
  hClM : SpecMono D.S_clean
  hScM : SpecMono D.S_scan
  hFiM : SpecMono D.S_find
  hSfM : SpecMono D.S_safe
  hAxM : SpecMono D.S_std3Ax
  hQuM : SpecMono D.S_stdQ
  hEnM : SpecMono D.S_enq
  hPuM : SpecMono D.S_push
  hFb : Γ.Has "lk_ro_check_expr_std3" D.S_fb
  hIsPtr : Γ.Has "lk_ro_is_ptr" D.S_isPtr
  hIsGnd : Γ.Has "lk_ro_expr_is_ground" D.S_isGnd
  hTag : Γ.Has "lk_ro_obj_tag" D.S_tag
  hCget : Γ.Has "lk_ro_ctor_get" D.S_cget
  hClean : Γ.Has "lk_ro_env_clean_lookup" D.S_clean
  hScan : Γ.Has "lk_ro_scan_expr_stk" D.S_scan
  hFind : Γ.Has "lk_ro_env_find" D.S_find
  hSafe : Γ.Has "lk_ro_cinfo_is_safe_decl" D.S_safe
  hStd3Ax : Γ.Has "lk_ro_name_is_std3_axiom" D.S_std3Ax
  hStdQ : Γ.Has "lk_ro_name_is_std_quot" D.S_stdQ
  hEnq : Γ.Has "lk_ro_enqueue_cinfo_names" D.S_enq
  hPush : Γ.Has "lk_ro_push_cinfo_exprs" D.S_push

/-- Scan-tail CPS spec for one constant in `lk_ro_check_expr_std3_cached`. -/
@[expose] def lkRoCachedBfsScanSpec (D : LkRoCachedStd3Specs)
    (sc dm stepsNext : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (kNext : BitVec 64 → Mem 64 → Prop) : Prop :=
  lkCps D.S_scan (sc, dm, stepsNext, ()) (fun (steps2, ()) m7 =>
    ∃ (esp2 : BitVec 64) (Re2 : Mem 64 → Prop),
      (cell64 (sc + 16#64) esp2 ⋆ Re2) m7 ∧
      if esp2 ≠ 0#64 then Q (0#32, ()) m7 else kNext steps2 m7) m

/-- Enqueue-push-scan CPS spec for one non-clean constant in `lk_ro_check_expr_std3_cached`. -/
@[expose] def lkRoCachedBfsEnqSpec (D : LkRoCachedStd3Specs)
    (sc stk exprCap vis visCap ci stepsNext : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (kNext : BitVec 64 → Mem 64 → Prop) : Prop :=
  lkCps D.S_enq (ci, vis, visCap, sc + 40#64, ()) (fun (eok, ()) m1 =>
    if eok = 0#32 then Q (0#32, ()) m1
    else ∃ (oldSp : BitVec 64) (Rsp : Mem 64 → Prop),
      (cell64 (sc + 16#64) oldSp ⋆ Rsp) m1 ∧
      ∀ m2, (cell64 (sc + 16#64) 0#64 ⋆ Rsp) m2 →
        lkCps D.S_push (ci, stk, exprCap, sc + 16#64, ()) (fun (pok, ()) m3 =>
          if pok = 0#32 then Q (0#32, ()) m3
          else lkCps D.S_cget (ci, 0#32, ()) (fun (v, ()) m4 =>
            lkCps D.S_cget (v, 0#32, ()) (fun (cval, ()) m5 =>
              lkCps D.S_cget (cval, 1#32, ()) (fun (lps, ()) m6 =>
                let dm := if lps = 1#64 then 0x00000F0000000000#64
                  else 0x0000070000000000#64
                lkRoCachedBfsScanSpec D sc dm stepsNext m6 Q kNext)
              m5) m4) m3) m2) m

/-- Leaf-pruned BFS loop CPS spec for `lk_ro_check_expr_std3_cached`. -/
@[expose] def lkRoCachedBfsLoopSpec (D : LkRoCachedStd3Specs)
    (env sc lkEnvPtr stk exprCap vis visCap maxSteps pathBuf : BitVec 64) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Post [i32] → Prop
  | 0, _, vh, m, Q =>
    ∃ (vl : BitVec 64) (Rv : Mem 64 → Prop),
      (cell64 (sc + 40#64) vl ⋆ Rv) m ∧ vh.ult vl = false ∧
      ∃ (oldSp : BitVec 64) (Rs : Mem 64 → Prop),
        (cell64 (sc + 16#64) oldSp ⋆ Rs) m ∧
        ∀ m', (cell64 (sc + 16#64) 0#64 ⋆ Rs) m' → Q (1#32, ()) m'
  | fuel + 1, steps, vh, m, Q =>
    ∃ (vl : BitVec 64) (Rv : Mem 64 → Prop),
      (cell64 (sc + 40#64) vl ⋆ Rv) m ∧
      if vh.ult vl = false then
        ∃ (oldSp : BitVec 64) (Rs : Mem 64 → Prop),
          (cell64 (sc + 16#64) oldSp ⋆ Rs) m ∧
          ∀ m', (cell64 (sc + 16#64) 0#64 ⋆ Rs) m' → Q (1#32, ()) m'
      else if maxSteps.ule steps = true then Q (0#32, ()) m
      else ∃ (nm : BitVec 64) (Rn : Mem 64 → Prop),
        (cell64 (vis + vh * 8#64) nm ⋆ Rn) m ∧
        lkCps D.S_clean (lkEnvPtr, nm, ()) (fun (clCi, ()) mCl =>
          if clCi ≠ 0#64 then
            lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk exprCap vis visCap maxSteps pathBuf
              fuel (steps + 1#64) (vh + 1#64) mCl Q
          else lkCps D.S_find (env, nm, pathBuf, 64#64, ()) (fun (ci, ()) mF =>
            if ci = 0#64 then Q (0#32, ()) mF
            else lkCps D.S_safe (ci, ()) (fun (sf, ()) mS =>
              if sf = 0#32 then Q (0#32, ()) mS
              else lkCps D.S_tag (ci, ()) (fun (ciTag, ()) mT =>
                let kNext (steps2 : BitVec 64) (m7 : Mem 64) : Prop :=
                  lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk exprCap vis visCap maxSteps pathBuf
                    fuel steps2 (vh + 1#64) m7 Q
                let kEnq (mE : Mem 64) : Prop :=
                  lkRoCachedBfsEnqSpec D sc stk exprCap vis visCap ci (steps + 1#64) mE Q kNext
                if ciTag = 0#32 then
                  lkCps D.S_std3Ax (nm, ()) (fun (axOk, ()) mA =>
                    if axOk = 0#32 then Q (0#32, ()) mA else kEnq mA) mT
                else if ciTag = 4#32 then
                  lkCps D.S_stdQ (nm, ()) (fun (qOk, ()) mQ =>
                    if qOk = 0#32 then Q (0#32, ()) mQ else kEnq mQ) mT
                else lkCps D.S_stdQ (nm, ()) (fun (isQ, ()) mQ =>
                  if isQ ≠ 0#32 then Q (0#32, ()) mQ else kEnq mQ) mT) mS) mF) mCl) m

/-- BFS-entry CPS spec for `lk_ro_check_expr_std3_cached` after the O(1) `.const` fast path. -/
@[expose] def lkRoCachedBfsEntrySpec (D : LkRoCachedStd3Specs)
    (env proofO sc lkEnvPtr : BitVec 64) (mB : Mem 64) (Q : Post [i32]) : Prop :=
  lkCps D.S_isPtr (env, ()) (fun (ipe, ()) m1 =>
    if ipe = 0#32 ∨ sc = 0#64 then Q (0#32, ()) m1
    else ∃ (stk eCap vis vCap maxS pBuf pCap : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 sc stk ⋆ cell64 (sc + 8#64) eCap ⋆ cell64 (sc + 24#64) vis ⋆
       cell64 (sc + 32#64) vCap ⋆ cell64 (sc + 48#64) maxS ⋆
       cell64 (sc + 56#64) pBuf ⋆ cell64 (sc + 64#64) pCap ⋆ R0) m1 ∧
      if stk = 0#64 ∨ eCap = 0#64 ∨ vis = 0#64 ∨ vCap = 0#64 ∨ pBuf = 0#64 ∨
          pCap.ult 64#64 = true then Q (0#32, ()) m1
      else lkCps D.S_isPtr (proofO, ()) (fun (ip2, ()) m2 =>
        if ip2 = 0#32 then Q (0#32, ()) m2
        else lkCps D.S_isGnd (proofO, ()) (fun (ig2, ()) m3 =>
          if ig2 = 0#32 then Q (0#32, ()) m3
          else ∃ (oldE oldSp oldVl : BitVec 64) (Rw : Mem 64 → Prop),
            (cell64 sc stk ⋆ cell64 (sc + 8#64) eCap ⋆ cell64 (sc + 24#64) vis ⋆
             cell64 (sc + 32#64) vCap ⋆ cell64 (sc + 48#64) maxS ⋆
             cell64 (sc + 56#64) pBuf ⋆ cell64 stk oldE ⋆
             cell64 (sc + 16#64) oldSp ⋆ cell64 (sc + 40#64) oldVl ⋆ Rw) m3 ∧
            ∀ m4,
              (cell64 sc stk ⋆ cell64 (sc + 8#64) eCap ⋆ cell64 (sc + 24#64) vis ⋆
               cell64 (sc + 32#64) vCap ⋆ cell64 (sc + 48#64) maxS ⋆
               cell64 (sc + 56#64) pBuf ⋆ cell64 stk proofO ⋆
               cell64 (sc + 16#64) 1#64 ⋆ cell64 (sc + 40#64) 0#64 ⋆ Rw) m4 →
              lkCps D.S_scan (sc, 0x00000F0000000000#64, 0#64, ()) (fun (steps0, ()) m5 =>
                ∃ (esp : BitVec 64) (Re : Mem 64 → Prop),
                  (cell64 (sc + 16#64) esp ⋆ Re) m5 ∧
                  if esp ≠ 0#64 then Q (0#32, ()) m5
                  else ∃ fuel : Nat,
                    lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk eCap vis vCap maxS pBuf
                      fuel steps0 0#64 m5 Q) m4) m2) m1) mB

/-- Full CPS contract for `lk_ro_check_expr_std3_cached(env, proof_o, sc, lk_env_ptr)`:
delegates to `lk_ro_check_expr_std3` if `lk_env_ptr == 0`, short-circuits in O(1) on clean
ground `.const c []`, and otherwise runs the leaf-pruned BFS loop! -/
@[expose] def lkRoCheckExprStd3CachedSpec (D : LkRoCachedStd3Specs) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (env, proofO, sc, lkEnvPtr, ()) m Q _ =>
    if lkEnvPtr = 0#64 then lkCps D.S_fb (env, proofO, sc, ()) Q m
    else
      let kBfs (mB : Mem 64) : Prop := lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr mB Q
      lkCps D.S_isPtr (proofO, ()) (fun (ip0, ()) m0 =>
        if ip0 = 0#32 then kBfs m0
        else lkCps D.S_isGnd (proofO, ()) (fun (ig0, ()) m1 =>
          if ig0 = 0#32 then kBfs m1
          else lkCps D.S_tag (proofO, ()) (fun (tg0, ()) m2 =>
            if tg0 ≠ 4#32 then kBfs m2
            else lkCps D.S_cget (proofO, 1#32, ()) (fun (us0, ()) m3 =>
              if us0 ≠ 1#64 then kBfs m3
              else lkCps D.S_cget (proofO, 0#32, ()) (fun (cnm0, ()) m4 =>
                lkCps D.S_clean (lkEnvPtr, cnm0, ()) (fun (cl0, ()) m5 =>
                  if cl0 ≠ 0#64 then Q (1#32, ()) m5 else kBfs m5) m4) m3) m2) m1) m0) m

private theorem lk_ro_check_expr_std3_cached_enq_wp (Γ : Env) (D : LkRoCachedStd3Specs)
    (hE : LkRoCachedStd3EnvOk Γ D)
    {sc stk eCap vis vCap ci stepsNext vhNext : BitVec 64} {mE : Mem 64}
    {Q : Post [i32]} {X : XPost} {kNext : BitVec 64 → Mem 64 → Prop}
    {L : Cont [i64, i64]} {okE okP okSp okLp}
    (hEnq : lkRoCachedBfsEnqSpec D sc stk eCap vis vCap ci stepsNext mE Q kNext)
    (hCont : ∀ steps2 m7, kNext steps2 m7 → L (steps2, vhNext, ()) m7) :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64, args := (.var sc, .imm 40, ()) } fun p49 =>
       .call "lk_ro_enqueue_cinfo_names" (as := [i64, i64, i64, i64]) (bs := [i32])
        (.var ci, .var vis, .var vCap, .var p49.1, ()) fun p50 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okE,
          args := (.var p50.1, .imm 0, ()) } fun p51 =>
       .jnz (.var p51.1) (.ret (.imm 0, ()))
       (.let_ (ts := [i64])
         { sig := [i64, i64], code := OpCode.add i64, args := (.var sc, .imm 16, ()) } fun p52 =>
        .store (t := i64) (.imm 0) (.var p52.1)
        (.let_ (ts := [i64])
          { sig := [i64, i64], code := OpCode.add i64, args := (.var sc, .imm 16, ()) } fun p53 =>
         .call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
          (.var ci, .var stk, .var eCap, .var p53.1, ()) fun p54 =>
         .let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okP,
            args := (.var p54.1, .imm 0, ()) } fun p55 =>
         .jnz (.var p55.1) (.ret (.imm 0, ()))
         (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
           (.var ci, .imm 0, ()) fun p56 =>
          .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
           (.var p56.1, .imm 0, ()) fun p57 =>
          .group (sig := [[i64]])
            (fun _ =>
              Blocks.cons (ts := [i64])
                (fun p58 =>
                  .call "lk_ro_scan_expr_stk" (as := [i64, i64, i64]) (bs := [i64])
                   (.var sc, .var p58.1, .var stepsNext, ()) fun p59 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (.var sc, .imm 16, ()) } fun p60 =>
                  .load i64 (.var p60.1) fun ld =>
                  .let_ (ts := [Ty.bool])
                   { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool okSp,
                     args := (.var ld, .imm 0, ()) } fun p61 =>
                  .jnz (.var p61.1) (.ret (.imm 0, ()))
                    (.jump L (.var p59.1, .var vhNext, ())))
                Blocks.nil)
            (fun Js =>
              .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
               (.var p57.1, .imm 1, ()) fun p62 =>
              .let_ (ts := [Ty.bool])
               { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool okLp,
                 args := (.var p62.1, .imm 1, ()) } fun p63 =>
              .jnz (.var p63.1)
                (.jump Js.1 (.imm 0x00000F0000000000, ()))
                (.jump Js.1 (.imm 0x0000070000000000, ()))))))) mE := by
  dsimp only [lkRoCachedBfsEnqSpec] at hEnq
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hE.hEnq hE.hEnM hEnq fun ⟨eok, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases heok : eok = 0#32
    · rw [ite_eq_left heok] at h1; subst heok; clear hCont; sym => fsteps
    rw [ite_eq_right heok] at h1; rcases h1 with ⟨oldSp, Rsp, hmsp, hk2⟩
    sym => fsteps_nogrp; ftactic =>
      rename_i m2 hm2
      have h2 := hk2 m2 (by framecalc using hm2)
      clear hmsp hk2 hm2
      refine wp_call_m hE.hPush hE.hPuM h2 fun ⟨pok, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hpok : pok = 0#32
      · rw [ite_eq_left hpok] at h3; subst hpok; clear hCont; sym => fsteps
      rw [ite_eq_right hpok] at h3; sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hE.hCget hE.hCgM h3 fun ⟨v, ⟨⟩⟩ m4 h4 => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hE.hCget hE.hCgM h4 fun ⟨cval, ⟨⟩⟩ m5 h5 => ?_
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jdm, ⟨⟩⟩ ⟨hJdm, _⟩; dsimp only [Blocks.get] at hJdm
            have hAfterDm : ∀ dm m6,
                lkRoCachedBfsScanSpec D sc dm stepsNext m6 Q kNext →
                _Jdm (dm, ()) m6 := by
              intro dm m6 hDm; apply hJdm
              refine wp_call_m hE.hScan hE.hScM hDm
                fun ⟨steps2, ⟨⟩⟩ m7 ⟨esp2, Re2, hme2, h7⟩ => ?_
              dsimp only at h7 ⊢
              by_cases he2 : esp2 ≠ 0#64
              · rw [ite_eq_left he2] at h7; clear hCont; sym => fsteps
              rw [ite_eq_right he2] at h7
              have he20 : esp2 = 0#64 := Classical.not_not.mp he2; subst he20
              have hnext := hCont steps2 m7 h7; clear hCont; sym => fsteps
            clear hJdm
            refine wp_call_m hE.hCget hE.hCgM h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_
            dsimp only at h6 ⊢
            by_cases hl1 : lps = 1#64
            · rw [ite_eq_left hl1] at h6; subst hl1
              have hgo := hAfterDm 0x00000F0000000000#64 m6 h6
              clear hAfterDm; sym => fsteps
            · rw [ite_eq_right hl1] at h6
              have hgo := hAfterDm 0x0000070000000000#64 m6 h6
              clear hAfterDm; sym => fsteps

private theorem lk_ro_check_expr_std3_cached_fastpath_wp (Γ : Env) (D : LkRoCachedStd3Specs)
    (hE : LkRoCachedStd3EnvOk Γ D)
    {env proofO sc lkEnvPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {Jbfs : Cont []} {ok1 ok2 ok3 ok4 ok5}
    (hRunBfs : ∀ mB, lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr mB Q → Jbfs () mB)
    (h : lkCps D.S_isPtr (proofO, ()) (fun (ip0, ()) m0 =>
      if ip0 = 0#32 then lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr m0 Q
      else lkCps D.S_isGnd (proofO, ()) (fun (ig0, ()) m1 =>
        if ig0 = 0#32 then lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr m1 Q
        else lkCps D.S_tag (proofO, ()) (fun (tg0, ()) m2 =>
          if tg0 ≠ 4#32 then lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr m2 Q
          else lkCps D.S_cget (proofO, 1#32, ()) (fun (us0, ()) m3 =>
            if us0 ≠ 1#64 then lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr m3 Q
            else lkCps D.S_cget (proofO, 0#32, ()) (fun (cnm0, ()) m4 =>
              lkCps D.S_clean (lkEnvPtr, cnm0, ()) (fun (cl0, ()) m5 =>
                if cl0 ≠ 0#64 then Q (1#32, ()) m5
                else lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr m5 Q)
              m4) m3) m2) m1) m0) m) :
    wp Γ Q X
      (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var proofO, ()) fun p2 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok1,
          args := (.var p2.1, .imm 0, ()) } fun p3 =>
       .jnz (.var p3.1)
        (.call "lk_ro_expr_is_ground" (as := [i64]) (bs := [i32]) (.var proofO, ()) fun p4 =>
         .let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok2,
            args := (.var p4.1, .imm 0, ()) } fun p5 =>
         .jnz (.var p5.1)
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var proofO, ()) fun p6 =>
           .let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok3,
              args := (.var p6.1, .imm 4, ()) } fun p7 =>
           .jnz (.var p7.1)
            (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
              (.var proofO, .imm 1, ()) fun p8 =>
             .let_ (ts := [Ty.bool])
              { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok4,
                args := (.var p8.1, .imm 1, ()) } fun p9 =>
             .jnz (.var p9.1)
              (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                (.var proofO, .imm 0, ()) fun p10 =>
               .call "lk_ro_env_clean_lookup" (as := [i64, i64]) (bs := [i64])
                (.var lkEnvPtr, .var p10.1, ()) fun p11 =>
               .let_ (ts := [Ty.bool])
                { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool ok5,
                  args := (.var p11.1, .imm 0, ()) } fun p12 =>
               .jnz (.var p12.1) (.ret (.imm 1, ())) (.jump Jbfs ()))
              (.jump Jbfs ()))
            (.jump Jbfs ()))
          (.jump Jbfs ()))
        (.jump Jbfs ())) m := by
  refine wp_call_m hE.hIsPtr hE.hIpM h fun ⟨ip0, ⟨⟩⟩ m0 h0 => ?_
  dsimp only at h0 ⊢
  by_cases hip0 : ip0 = 0#32
  · rw [ite_eq_left hip0] at h0; subst hip0
    have hgo := hRunBfs m0 h0; clear hRunBfs; sym => fsteps
  rw [ite_eq_right hip0] at h0; sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hE.hIsGnd hE.hIgM h0 fun ⟨ig0, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hig0 : ig0 = 0#32
    · rw [ite_eq_left hig0] at h1; subst hig0
      have hgo := hRunBfs m1 h1; clear hRunBfs; sym => fsteps
    rw [ite_eq_right hig0] at h1; sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hE.hTag hE.hTgM h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases htg0 : tg0 ≠ 4#32
      · rw [ite_eq_left htg0] at h2
        have hgo := hRunBfs m2 h2; clear hRunBfs; sym => fsteps
      rw [ite_eq_right htg0] at h2; have ht4 : tg0 = 4#32 := Classical.not_not.mp htg0; subst ht4
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hE.hCget hE.hCgM h2 fun ⟨us0, ⟨⟩⟩ m3 h3 => ?_
        dsimp only at h3 ⊢
        by_cases hus0 : us0 ≠ 1#64
        · rw [ite_eq_left hus0] at h3
          have hgo := hRunBfs m3 h3; clear hRunBfs; sym => fsteps
        rw [ite_eq_right hus0] at h3
        have hu1 : us0 = 1#64 := Classical.not_not.mp hus0; subst hu1
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hE.hCget hE.hCgM h3 fun ⟨cnm0, ⟨⟩⟩ m4 h4 => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hE.hClean hE.hClM h4 fun ⟨cl0, ⟨⟩⟩ m5 h5 => ?_
            dsimp only at h5 ⊢
            by_cases hcl0 : cl0 ≠ 0#64
            · rw [ite_eq_left hcl0] at h5; clear hRunBfs; sym => fsteps
            rw [ite_eq_right hcl0] at h5
            have hcl00 : cl0 = 0#64 := Classical.not_not.mp hcl0; subst hcl00
            have hgo := hRunBfs m5 h5; clear hRunBfs; sym => fsteps

private theorem lk_ro_check_expr_std3_cached_bfs_wp (Γ : Env) (D : LkRoCachedStd3Specs)
    {env sc lkEnvPtr stk eCap vis vCap maxS pBuf steps0 : BitVec 64} {m5 : Mem 64}
    {Q : Post [i32]} {X : XPost} {fuel0 : Nat}
    (h0 : lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk eCap vis vCap maxS pBuf
      fuel0 steps0 0#64 m5 Q)
    {bodies : Tup Cont [[i64, i64]] → Blocks Val Cont [i32] [[i64, i64]]}
    (hstep : ∀ (_L : Cont [i64, i64]) (fuel : Nat) (steps vh : BitVec 64) (ml : Mem 64),
      lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk eCap vis vCap maxS pBuf fuel steps vh ml Q →
      (∀ f' st' vh' m', f' < fuel →
        lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk eCap vis vCap maxS pBuf f' st' vh' m' Q →
        _L (st', vh', ()) m') →
      wp Γ Q X (Blocks.get (bodies (_L, ())) .here (steps, vh, ())) ml) :
    wp Γ Q X (.group (sig := [[i64, i64]]) bodies fun Js =>
      .jump Js.1 (.var steps0, .imm 0#64, ())) m5 :=
  wp_while_record_mem (ts := [i64, i64]) (α := Nat × BitVec 64 × BitVec 64)
    (fun (_, st, vh) => (st, vh, ())) (fun (f, _, _) => f)
    (fun (f, st, vh) ml =>
      lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk eCap vis vCap maxS pBuf f st vh ml Q)
    (fun _L hL => hL (fuel0, steps0, 0#64) m5 h0)
    fun _L (f, st, vh) ml hcur ih =>
      hstep _L f st vh ml hcur fun f' st' vh' m' hlt h' => ih (f', st', vh') m' hlt h'

theorem lk_ro_check_expr_std3_cached_wp (Γ : Env) (D : LkRoCachedStd3Specs)
    (hE : LkRoCachedStd3EnvOk Γ D) :
    ∀ xs m Q X, lkRoCheckExprStd3CachedSpec D xs m Q X →
      Func.wp Γ lk_ro_check_expr_std3_cached.body xs m Q X := by
  dsimp [lk_ro_check_expr_std3_cached]; rintro ⟨env, proofO, sc, lkEnvPtr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_ro_check_expr_std3_cached_body; dsimp only [lkRoCheckExprStd3CachedSpec] at h
  by_cases hlk : lkEnvPtr = 0#64
  · rw [ite_eq_left hlk] at h; subst hlk; sym => fsteps; ftactic =>
      exact wp_call_m hE.hFb hE.hFbM h fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hlk] at h
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jbfs, ⟨⟩⟩ ⟨hJbfs, _⟩; dsimp only [Blocks.get] at hJbfs
    have hRunBfs : ∀ mB, lkRoCachedBfsEntrySpec D env proofO sc lkEnvPtr mB Q → _Jbfs () mB := by
      clear h; intro mB hB; apply hJbfs
      dsimp only [lkRoCachedBfsEntrySpec] at hB
      refine wp_call_m hE.hIsPtr hE.hIpM hB fun ⟨ipe, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases h1b : ipe = 0#32 ∨ sc = 0#64
      · rw [ite_eq_left h1b] at h1
        rcases h1b with rfl | rfl
        · sym => fsteps
        · by_cases hipe : ipe = 0#32; · subst hipe; sym => fsteps
          sym => fsteps
      rw [ite_eq_right h1b] at h1; have ⟨hipe, hsc0⟩ := not_or.mp h1b
      rcases h1 with ⟨stk, eCap, vis, vCap, maxS, pBuf, pCap, R0, hm0, hbr⟩
      by_cases hbad : stk = 0#64 ∨ eCap = 0#64 ∨ vis = 0#64 ∨ vCap = 0#64 ∨ pBuf = 0#64 ∨
          pCap.ult 64#64 = true
      · rw [ite_eq_left hbad] at hbr
        by_cases h1 : stk = 0#64; · subst h1; sym => fsteps
        by_cases h2 : eCap = 0#64; · subst h2; sym => fsteps
        by_cases h3 : vis = 0#64; · subst h3; sym => fsteps
        by_cases h4 : vCap = 0#64; · subst h4; sym => fsteps
        by_cases h5 : pBuf = 0#64; · subst h5; sym => fsteps
        have h6 := ((((hbad.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left
          h4).resolve_left h5
        sym => fsteps
      rw [ite_eq_right hbad] at hbr
      have ⟨hs1, hbad1⟩ := not_or.mp hbad; have ⟨hs2, hbad2⟩ := not_or.mp hbad1
      have ⟨hs3, hbad3⟩ := not_or.mp hbad2; have ⟨hs4, hbad4⟩ := not_or.mp hbad3
      have ⟨hs5, hs6n⟩ := not_or.mp hbad4
      have hs6 : pCap.ult 64#64 = false := Bool.eq_false_iff.mpr hs6n
      clear hbad hbad1 hbad2 hbad3 hbad4 hs6n
      sym => fsteps; ftactic =>
        clear hm0 R0
        refine wp_call_m hE.hIsPtr hE.hIpM hbr fun ⟨ip2, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢
        by_cases hip2 : ip2 = 0#32; · rw [ite_eq_left hip2] at h2; subst hip2; sym => fsteps
        rw [ite_eq_right hip2] at h2; sym => fsteps; ftactic =>
          refine wp_call_m hE.hIsGnd hE.hIgM h2 fun ⟨ig2, ⟨⟩⟩ m3 h3 => ?_
          dsimp only at h3 ⊢
          by_cases hig2 : ig2 = 0#32; · rw [ite_eq_left hig2] at h3; subst hig2; sym => fsteps
          rw [ite_eq_right hig2] at h3
          rcases h3 with ⟨oldE, oldSp, oldVl, Rw, hmw, hk4⟩
          sym => fsteps; ftactic =>
            rename_i m4 hm4
            have h4 := hk4 m4 (by framecalc using hm4)
            clear hmw hk4 hm4
            refine wp_call_m hE.hScan hE.hScM h4 fun ⟨steps0, ⟨⟩⟩ m5 ⟨esp, Re, hm5, h5⟩ => ?_
            dsimp only at h5 ⊢
            by_cases hesp : esp ≠ 0#64; · rw [ite_eq_left hesp] at h5; sym => fsteps
            rw [ite_eq_right hesp] at h5
            have hesp0 : esp = 0#64 := Classical.not_not.mp hesp; subst hesp0
            rcases h5 with ⟨fuel0, hf0⟩
            clear h1b hipe hsc0 hs1 hs2 hs3 hs4 hs5 hs6 hip2 hig2 hesp hJbfs
            sym => fsteps_nogrp; ftactic =>
              clear hm5 Re
              refine lk_ro_check_expr_std3_cached_bfs_wp Γ D hf0 fun _L fuel st vh ml hcur ih => ?_
              dsimp only [Blocks.get] at hcur ⊢
              cases fuel with
              | zero =>
                rcases hcur with ⟨vl, Rv, hmv, hult, oldSp, Rs, hms, hQ1⟩
                clear ih; sym => fsteps; ftactic => framecalc
              | succ fuel' =>
                rcases hcur with ⟨vl, Rv, hmv, hbrL⟩
                by_cases hult : vh.ult vl = false
                · rw [ite_eq_left hult] at hbrL; rcases hbrL with ⟨oldSp, Rs, hms, hQ1⟩
                  clear ih; sym => fsteps; ftactic => framecalc
                rw [ite_eq_right hult] at hbrL
                have hultT : vh.ult vl = true := by cases hx : vh.ult vl <;> simp [hx] at hult ⊢
                by_cases hlim : maxS.ule st = true
                · rw [ite_eq_left hlim] at hbrL; clear ih; sym => fsteps
                rw [ite_eq_right hlim] at hbrL
                have hlimF : maxS.ule st = false := Bool.eq_false_iff.mpr hlim
                rcases hbrL with ⟨nm, Rn, hmn, hCl⟩
                sym => fsteps_nogrp; ftactic =>
                  clear hmv Rv hmn Rn
                  refine wp_call_m hE.hClean hE.hClM hCl fun ⟨clCi, ⟨⟩⟩ mCl hCl2 => ?_
                  dsimp only at hCl2 ⊢
                  by_cases hcl : clCi ≠ 0#64
                  · rw [ite_eq_left hcl] at hCl2
                    have hnext := ih fuel' (st + 1#64) (vh + 1#64) mCl (Nat.lt_succ_self _) hCl2
                    clear ih; sym => fsteps
                  rw [ite_eq_right hcl] at hCl2
                  have hcl0 : clCi = 0#64 := Classical.not_not.mp hcl; subst hcl0
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hE.hFind hE.hFiM hCl2 fun ⟨ci, ⟨⟩⟩ mF hF => ?_
                    dsimp only at hF ⊢
                    by_cases hci : ci = 0#64
                    · rw [ite_eq_left hci] at hF; subst hci; clear ih; sym => fsteps
                    rw [ite_eq_right hci] at hF; sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hE.hSafe hE.hSfM hF fun ⟨sf, ⟨⟩⟩ mS hS => ?_
                      dsimp only at hS ⊢
                      by_cases hsf : sf = 0#32
                      · rw [ite_eq_left hsf] at hS; subst hsf; clear ih; sym => fsteps
                      rw [ite_eq_right hsf] at hS; sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hE.hTag hE.hTgM hS fun ⟨ciTag, ⟨⟩⟩ mT hT => ?_
                        dsimp only at hT ⊢
                        rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩; dsimp only [Blocks.get] at hJtag
                        have hAfterTag : ∀ mE,
                            lkRoCachedBfsEnqSpec D sc stk eCap vis vCap ci (st + 1#64) mE Q
                              (fun steps2 m7 => lkRoCachedBfsLoopSpec D env sc lkEnvPtr stk eCap
                                vis vCap maxS pBuf fuel' steps2 (vh + 1#64) m7 Q) →
                            _Jtag () mE := fun mE hEnqS =>
                          hJtag () mE (lk_ro_check_expr_std3_cached_enq_wp Γ D hE hEnqS
                            fun steps2 m7 h7 => ih fuel' steps2 (vh + 1#64) m7
                              (Nat.lt_succ_self _) h7)
                        clear hJtag
                        by_cases hax : ciTag = 0#32
                        · rw [ite_eq_left hax] at hT; subst hax; sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hE.hStd3Ax hE.hAxM hT fun ⟨axOk, ⟨⟩⟩ mA hA => ?_
                            dsimp only at hA ⊢
                            by_cases ha0 : axOk = 0#32
                            · rw [ite_eq_left ha0] at hA; subst ha0; clear ih hAfterTag
                              sym => fsteps
                            rw [ite_eq_right ha0] at hA
                            have hgo := hAfterTag mA hA; clear hAfterTag ih; sym => fsteps
                        rw [ite_eq_right hax] at hT
                        sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_Jtag2, ⟨⟩⟩ ⟨hJtag2, _⟩; dsimp only [Blocks.get] at hJtag2
                          have hAfterTag2 : ∀ mE, _ → _Jtag2 () mE := fun mE hAT =>
                            hJtag2 () mE (hAfterTag mE hAT)
                          clear hJtag2 hAfterTag
                          by_cases hqt : ciTag = 4#32
                          · rw [ite_eq_left hqt] at hT; subst hqt; sym => fsteps_nogrp; ftactic =>
                              refine wp_call_m hE.hStdQ hE.hQuM hT fun ⟨qOk, ⟨⟩⟩ mQ hQ => ?_
                              dsimp only at hQ ⊢
                              by_cases hq0 : qOk = 0#32
                              · rw [ite_eq_left hq0] at hQ; subst hq0; clear ih hAfterTag2
                                sym => fsteps
                              rw [ite_eq_right hq0] at hQ
                              have hgo := hAfterTag2 mQ hQ; clear hAfterTag2 ih; sym => fsteps
                          rw [ite_eq_right hqt] at hT; sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hE.hStdQ hE.hQuM hT fun ⟨isQ, ⟨⟩⟩ mQ hQ => ?_
                            dsimp only at hQ ⊢
                            by_cases hq0 : isQ ≠ 0#32
                            · rw [ite_eq_left hq0] at hQ; clear ih hAfterTag2; sym => fsteps
                            rw [ite_eq_right hq0] at hQ
                            have hq00 : isQ = 0#32 := Classical.not_not.mp hq0; subst hq00
                            have hgo := hAfterTag2 mQ hQ; clear hAfterTag2 ih; sym => fsteps
    clear hJbfs
    exact lk_ro_check_expr_std3_cached_fastpath_wp Γ D hE hRunBfs h

end

private theorem lkProofGateCacheProofs_std3_bundle : True := by
  let _ := @lk_ro_env_clean_lookup_wp
  let _ := @lk_ro_const_proof_fastpath_wp
  let _ := @lk_ro_check_expr_std3_cached_wp
  trivial

#assert_std3 lkProofGateCacheProofs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCacheProofs
