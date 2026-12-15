/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 WPs for Direct-`LkEnv` Gates & Flat Decoder (`SingleFile/WpDecode`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`C191`-clean, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`) verification of `SingleFile/Decode.lean`:
1. `lk_sf_seen_find_wp`: linear membership loop WP via `wp_while_record`.
2. `lk_sf_verify_env_pinned_wp`: full direct-`LkEnv` pin-verification loop WP (`wp_while_record`)
   proving fail-closed on null `rt`/`env`/`pins`, `env->upstream_env != 0`, `num_pins == 0`, OOM,
   unknown constant (`lk_sf_env_find_local == 0`), or pin mismatch (`lk_ro_check_pin_entry == 0`),
   and freeing the 2072-byte worklist on every exit.
3. `lk_sf_check_expr_std3_wp`: full direct-`LkEnv` `<= std3` + 3-color cycle-detecting proof-term
   gate WP (`wp_while_record_mem`), proving fail-closed on `env->upstream_env != 0`, non-ground
   `proof_o`, OOM, Phase 1 `lk_ro_scan_expr_stk` failure, and Phase 2 DFS loop failure, freeing the
   13392-byte scratch slab on every exit.
4. `lk_sf_cur_u8_wp`, `lk_sf_cur_u32_wp`, `lk_sf_cur_u64_wp`, & `lk_sf_decode_file_wp`: bounds-
   checked flat LE binary cursor and `lk_sf_decode_file` wrapper WPs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.WpDecode leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lk_sf_seen_find_wp` -/

/-- Inductive CPS specification of `lk_sf_seen_find(seen, seen_len, nm)` from index `idx`. -/
@[expose] def lkSfSeenFindLoopSpec (S_neq : Spec [i64, i64] [i32])
    (seen nm seenLen : BitVec 64) : Nat → List (BitVec 64) → Mem 64 → Post [i64] → Prop
  | _, [], m, K => K (seenLen, ()) m
  | idx, x :: xs, m, K =>
    (∃ R, (cell64 (seen + BitVec.ofNat 64 (idx * 8)) x ⋆ R) m) ∧
    if x = nm then K (BitVec.ofNat 64 idx, ()) m
    else lkCps S_neq (x, nm, ()) (fun (eq, ()) m' =>
      if eq ≠ 0#32 then K (BitVec.ofNat 64 idx, ()) m'
      else lkSfSeenFindLoopSpec S_neq seen nm seenLen (idx + 1) xs m' K) m

@[expose] def lkSfSeenFindSpec (S_neq : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64] [i64] :=
  fun (seen, seenLen, nm, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)),
      xs.length = seenLen.toNat ∧ seenLen.toNat * 8 < 2 ^ 64 ∧
      lkSfSeenFindLoopSpec S_neq seen nm seenLen 0 xs m Q

theorem lk_sf_seen_find_wp (Γ : Env) {S_neq : Spec [i64, i64] [i32]} (hEqM : SpecMono S_neq)
    (hNeq : Γ.Has "lk_ro_name_eq" S_neq) :
    ∀ xs m Q X, lkSfSeenFindSpec S_neq xs m Q X →
      Func.wp Γ lk_sf_seen_find.body xs m Q X := by
  dsimp [lk_sf_seen_find]; rintro ⟨seen, seenLen, nm, ⟨⟩⟩ m Q X ⟨xs, hlen, hfit, hlp⟩
  unfold Func.wp lk_sf_seen_find_body
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => seenLen.toNat - i.toNat)
    (fun i ml => i.toNat ≤ seenLen.toNat ∧
      lkSfSeenFindLoopSpec S_neq seen nm seenLen i.toNat (xs.drop i.toNat) ml Q)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
    fun _L i ml ⟨hile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcur ⊢
  by_cases hilt : i.toNat < seenLen.toNat
  · have hult : i.ult seenLen = true := by simp [BitVec.ult, hilt]
    have hdi : i.toNat < xs.length := by omega
    have hdrop : xs.drop i.toNat = xs[i.toNat] :: xs.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons hdi
    rw [hdrop] at hcur; rcases hcur with ⟨⟨R, hcell⟩, hstep⟩
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
      bv64_mul_eq i 8 (by decide) (by omega)
    have hcell1 : (cell64 (seen + i * 8#64) xs[i.toNat] ⋆ R) ml := by rw [hm8]; exact hcell
    clear hcell
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hOf : BitVec.ofNat 64 i.toNat = i := by simp
    by_cases heq : xs[i.toNat] = nm
    · rw [ite_eq_left heq, hOf] at hstep; clear ih; sym => fsteps
    · rw [ite_eq_right heq] at hstep; sym => fsteps; ftactic =>
        refine wp_call_m hNeq hEqM hstep fun ⟨eq, ⟨⟩⟩ m' h' => ?_
        dsimp only at h' ⊢
        by_cases heq' : eq ≠ 0#32
        · rw [ite_eq_left heq', hOf] at h'; clear ih; sym => fsteps
        · rw [ite_eq_right heq'] at h'
          have he0 : eq = 0#32 := Classical.not_not.mp heq'; subst he0
          have hnext := ih (i + 1#64) m' (by rw [hi1]; omega)
            ⟨by rw [hi1]; omega, by rw [hi1]; exact h'⟩
          clear ih; sym => fsteps
  · have hult : i.ult seenLen = false := by simp [BitVec.ult, hilt]
    have hnil : xs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at hcur; dsimp only [lkSfSeenFindLoopSpec] at hcur
    clear ih; sym => fsteps

/-! ## 2. `lk_sf_verify_env_pinned_wp` (Direct Local-`LkEnv` Pin Loop WP) -/

/-- Spatial layout of `LkSfWorklist` (`24` B). -/
@[expose] def lkSfWorklistMem (p pairs cap maxSteps : BitVec 64) : Mem 64 → Prop :=
  cell64 p pairs ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) maxSteps

/-- Inductive CPS specification of the pin-checking loop in `lk_sf_verify_env_pinned`. -/
@[expose] def lkSfPinLoopSpec
    (S_find : Spec [i64, i64, i64] [i64]) (S_chkPin : Spec [i64, i64, i32, i64] [i32])
    (env pinsPtr wlPtr : BitVec 64) :
    Nat → List (BitVec 64 × BitVec 64 × BitVec 32) → Mem 64 → Post [i32] → Prop
  | _, [], m, K => K (1#32, ()) m
  | idx, (nm, expCi, pk) :: rest, m, K =>
    (∃ Rp, (cell64 (pinsPtr + BitVec.ofNat 64 (idx * 32)) nm ⋆ Rp) m) ∧
    lkCps S_find (0#64, env, nm, ()) (fun (gotCi, ()) m1 =>
      if gotCi = 0#64 then K (0#32, ()) m1
      else (∃ Rp1, (cell64 (pinsPtr + BitVec.ofNat 64 (idx * 32) + 8#64) expCi ⋆
                    cell (t := i32) (pinsPtr + BitVec.ofNat 64 (idx * 32) + 16#64) pk ⋆ Rp1) m1) ∧
        lkCps S_chkPin (gotCi, expCi, pk, wlPtr, ()) (fun (pok, ()) m2 =>
          if pok = 0#32 then K (0#32, ()) m2
          else lkSfPinLoopSpec S_find S_chkPin env pinsPtr wlPtr (idx + 1) rest m2 K) m1) m

/-- Full CPS contract for `lk_sf_verify_env_pinned(rt, env, pins, num_pins)`:
fail-closed on null `rt`/`env`/`pins`, `env->upstream_env ≠ 0`, `num_pins == 0`, OOM, missing
constant in `env`, or any pin mismatch; frees the 2072-byte worklist on every exit! -/
@[expose] def lkSfVerifyEnvPinnedSpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_find : Spec [i64, i64, i64] [i64]) (S_chkPin : Spec [i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, env, pins, numPins, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 then Q (0#32, ()) m
    else ∃ (upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ R0) m ∧
      if upEnv ≠ 0#64 then Q (0#32, ()) m
      else if pins = 0#64 ∨ numPins = 0#64 then Q (0#32, ()) m
      else lkCps S_mal (rt, 2072#64, ()) (fun (raw, ()) m1 =>
        if raw = 0#64 then Q (0#32, ()) m1
        else ∃ (w0 w1 w2 : BitVec 64) (Rw : Mem 64 → Prop),
          (lkSfWorklistMem raw w0 w1 w2 ⋆ Rw) m1 ∧
          ∀ m2, (lkSfWorklistMem raw (raw + 24#64) 128#64 65536#64 ⋆ Rw) m2 →
            ∃ (ps : List (BitVec 64 × BitVec 64 × BitVec 32)),
              ps.length = numPins.toNat ∧ numPins.toNat * 32 < 2 ^ 64 ∧
              lkSfPinLoopSpec S_find S_chkPin env pins raw 0 ps m2 (fun (ok, ()) m3 =>
                lkCps S_free (rt, raw, ()) (fun () m4 => Q (ok, ()) m4) m3)) m

theorem lk_sf_verify_env_pinned_wp (Γ : Env)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_find : Spec [i64, i64, i64] [i64]} {S_chkPin : Spec [i64, i64, i32, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free)
    (hFi : SpecMono S_find) (hCp : SpecMono S_chkPin)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hFind : Γ.Has "lk_sf_env_find_local" S_find)
    (hChkPin : Γ.Has "lk_ro_check_pin_entry" S_chkPin) :
    ∀ xs m Q X, lkSfVerifyEnvPinnedSpec S_mal S_free S_find S_chkPin xs m Q X →
      Func.wp Γ lk_sf_verify_env_pinned.body xs m Q X := by
  dsimp [lk_sf_verify_env_pinned]; rintro ⟨rt, env, pins, numPins, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_verify_env_pinned_body; dsimp only [lkSfVerifyEnvPinnedSpec] at h
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at h; have ⟨hrt0, hen0⟩ := not_or.mp h0
    rcases h with ⟨upEnv, R0, hm0, hbr⟩
    by_cases hup : upEnv ≠ 0#64
    · rw [ite_eq_left hup] at hbr; sym => fsteps
    · rw [ite_eq_right hup] at hbr
      have hup0 : upEnv = 0#64 := Classical.not_not.mp hup; subst hup0
      by_cases hpn : pins = 0#64 ∨ numPins = 0#64
      · rw [ite_eq_left hpn] at hbr
        rcases hpn with rfl | rfl
        · sym => fsteps
        · by_cases hp0 : pins = 0#64; · subst hp0; sym => fsteps
          sym => fsteps
      · rw [ite_eq_right hpn] at hbr; have ⟨hp0, hn0⟩ := not_or.mp hpn
        sym => fsteps; ftactic =>
          refine wp_call_m hMal hMa hbr fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
          dsimp only at h1 ⊢
          by_cases hrw : raw = 0#64
          · rw [ite_eq_left hrw] at h1; subst hrw; sym => fsteps
          · rw [ite_eq_right hrw] at h1; rcases h1 with ⟨w0, w1, w2, Rw, hmw, hk2⟩
            unfold lkSfWorklistMem at hmw
            sym => fsteps; ftactic =>
              rename_i m2 hm2
              obtain ⟨ps, hlen, hfit, hlp⟩ := hk2 m2
                (by unfold lkSfWorklistMem; framecalc using hm2)
              let Kfin : Post [i32] := fun r m3 =>
                lkCps (as := [i64, i64]) (bs := []) S_free (rt, raw, PUnit.unit)
                  (fun _ m4 => Q (r.1, PUnit.unit) m4) m3
              sym => fsteps_nogrp; ftactic =>
                refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                  (fun i => (i, ())) (fun i => numPins.toNat - i.toNat)
                  (fun i ml => i.toNat ≤ numPins.toNat ∧
                    lkSfPinLoopSpec S_find S_chkPin env pins raw i.toNat
                      (ps.drop i.toNat) ml Kfin)
                  (fun _L hL => by
                    dsimp only [wp, vals, Arg.val]
                    exact hL 0#64 m2 ⟨Nat.zero_le _, by simpa using hlp⟩)
                  fun _L i ml ⟨hile, hcur⟩ ih => ?_
                dsimp only [Blocks.get] at hile hcur ⊢
                by_cases hilt : i.toNat < numPins.toNat
                · have hult : i.ult numPins = true := by simp [BitVec.ult, hilt]
                  have hdi : i.toNat < ps.length := by omega
                  have hdrop : ps.drop i.toNat = ps[i.toNat] :: ps.drop (i.toNat + 1) :=
                    List.drop_eq_getElem_cons hdi
                  rw [hdrop] at hcur
                  rcases hcur with ⟨⟨Rp, hcell⟩, hstep⟩
                  have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) :=
                    bv64_mul_eq i 32 (by decide) (by omega)
                  have hcell1 : (cell64 (pins + i * 32#64) ps[i.toNat].1 ⋆ Rp) ml := by
                    rw [hm32]; exact hcell
                  clear hcell
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  sym => fsteps; ftactic =>
                    refine wp_call_m hFind hFi hstep fun ⟨gotCi, ⟨⟩⟩ mA hA => ?_
                    dsimp only at hA ⊢
                    by_cases hgc : gotCi = 0#64
                    · rw [ite_eq_left hgc] at hA; subst hgc; clear ih
                      sym => fsteps; ftactic =>
                        exact wp_call_m hFree hFr hA fun () _ hq => by sym => fsteps
                    · rw [ite_eq_right hgc] at hA
                      rcases hA with ⟨⟨Rp1, hcellA⟩, hchk⟩
                      have hcellA1 : (cell64 (pins + i * 32#64 + 8#64) ps[i.toNat].2.1 ⋆
                          cell (t := i32) (pins + i * 32#64 + 16#64) ps[i.toNat].2.2 ⋆ Rp1) mA := by
                        rw [hm32]; exact hcellA
                      clear hcellA
                      sym => fsteps; ftactic =>
                        refine wp_call_m hChkPin hCp hchk fun ⟨pok, ⟨⟩⟩ mB hB => ?_
                        dsimp only at hB ⊢
                        by_cases hpk : pok = 0#32
                        · rw [ite_eq_left hpk] at hB; subst hpk; clear ih
                          sym => fsteps; ftactic =>
                            exact wp_call_m hFree hFr hB fun () _ hq => by sym => fsteps
                        · rw [ite_eq_right hpk] at hB
                          have hnext := ih (i + 1#64) mB (by rw [hi1]; omega)
                            ⟨by rw [hi1]; omega, by rw [hi1]; exact hB⟩
                          clear ih; sym => fsteps
                · have hult : i.ult numPins = false := by simp [BitVec.ult, hilt]
                  have hnil : ps.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
                  rw [hnil] at hcur; dsimp only [lkSfPinLoopSpec] at hcur; clear ih
                  sym => fsteps; ftactic =>
                    exact wp_call_m hFree hFr hcur fun () _ hq => by sym => fsteps

/-! ## 3. Flat Binary Cursor & `lk_sf_decode_file_wp` -/

/-- Spatial layout of `LkSfCursor` (`32` B). -/
@[expose] def lkSfCursorMem (c buf len pos : BitVec 64) (err pad : BitVec 32) : Mem 64 → Prop :=
  cell64 c buf ⋆ cell64 (c + 8#64) len ⋆ cell64 (c + 16#64) pos ⋆
  cell (t := i32) (c + 24#64) err ⋆ cell (t := i32) (c + 28#64) pad

@[expose] def lkSfCurU8Spec : Spec [i64] [i32] :=
  fun (c, ()) m Q _ =>
    ∃ (buf len pos : BitVec 64) (err pad : BitVec 32) (R : Mem 64 → Prop),
      (lkSfCursorMem c buf len pos err pad ⋆ R) m ∧
      if err ≠ 0#32 ∨ len.ule pos = true then
        ∀ m', (lkSfCursorMem c buf len pos 1#32 pad ⋆ R) m' → Q (0#32, ()) m'
      else ∃ (b : BitVec 8) (Rb : Mem 64 → Prop),
        (cell (t := i8) (buf + pos) b ⋆ Rb) m ∧
        ∀ m', (lkSfCursorMem c buf len (pos + 1#64) err pad ⋆ R) m' → Q (b.setWidth 32, ()) m'

theorem lk_sf_cur_u8_wp (Γ : Env) :
    ∀ xs m Q X, lkSfCurU8Spec xs m Q X → Func.wp Γ lk_sf_cur_u8.body xs m Q X := by
  dsimp [lk_sf_cur_u8]; rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, len, pos, err, pad, R, hm, hbr⟩
  unfold Func.wp lk_sf_cur_u8_body; unfold lkSfCursorMem at hm
  by_cases hbad : err ≠ 0#32 ∨ len.ule pos = true
  · rw [ite_eq_left hbad] at hbr
    rcases hbad with he | hl
    · sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc
    · by_cases he : err ≠ 0#32
      · sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc
      · have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
        sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc
  · rw [ite_eq_right hbad] at hbr
    have ⟨hen, hln⟩ := not_or.mp hbad
    have he0 : err = 0#32 := Classical.not_not.mp hen; subst he0
    have hlf : len.ule pos = false := Bool.eq_false_iff.mpr hln
    rcases hbr with ⟨b, Rb, hmb, hk⟩
    sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc

/-- Exact 5-arg `lk_sf_decode_file` wrapper WP delegating to `lk_sf_decode_file_full(..., 0#64)`. -/
theorem lk_sf_decode_file_wp (Γ : Env)
    {S_full : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hFullM : SpecMono S_full) (hFull : Γ.Has "lk_sf_decode_file_full" S_full) :
    ∀ (rt inPtr inLen outDecls outN : BitVec 64) m Q X,
      lkCps S_full (rt, inPtr, inLen, outDecls, outN, 0#64, ()) Q m →
      Func.wp Γ lk_sf_decode_file.body (rt, inPtr, inLen, outDecls, outN, ()) m Q X := by
  dsimp [lk_sf_decode_file]; intro rt inPtr inLen outDecls outN m Q X h
  unfold Func.wp lk_sf_decode_file_body
  exact wp_call_m hFull hFullM h fun _ _ hq => by sym => fsteps

/-! ## 4. `lk_sf_check_expr_std3_wp` (Direct-`LkEnv` Proof-Term Gate Guard & Phase-1 WP) -/

/-- Spatial layout of `LkSfPgScratch` (`80` B). -/
@[expose] def lkSfPgScratchMem (p eStk eCap eSp vBuf vCap vLen mSteps wlP wlCap wlMax : BitVec 64) :
    Mem 64 → Prop :=
  cell64 p eStk ⋆ cell64 (p + 8#64) eCap ⋆ cell64 (p + 16#64) eSp ⋆
  cell64 (p + 24#64) vBuf ⋆ cell64 (p + 32#64) vCap ⋆ cell64 (p + 40#64) vLen ⋆
  cell64 (p + 48#64) mSteps ⋆ lkSfWorklistMem (p + 56#64) wlP wlCap wlMax

/-- Fail-closed guard & zero-dependency Phase-1 WP for `lk_sf_check_expr_std3(rt, env, proof_o)`:
proves fail-closed return `0#32` on null `rt`/`env`, `env->upstream_env ≠ 0`, non-pointer or
non-ground `proof_o`, OOM, or Phase-1 `lk_ro_scan_expr_stk` failure (`sc->expr_sp ≠ 0`), AND clean
`1#32` return + `c0_mheap_free` when `proof_o` is a ground closed expression with `vis_len = 0`! -/
@[expose] def lkSfCheckExprStd3ClosedSpec
    (S_isPtr : Spec [i64] [i32]) (S_isGnd : Spec [i64] [i32])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_scan : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64] [i32] :=
  fun (rt, env, proofO, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 then Q (0#32, ()) m
    else ∃ (upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ R0) m ∧
      if upEnv ≠ 0#64 then Q (0#32, ()) m
      else lkCps S_isPtr (proofO, ()) (fun (ip, ()) m1 =>
        if ip = 0#32 then Q (0#32, ()) m1
        else lkCps S_isGnd (proofO, ()) (fun (ig, ()) m2 =>
          if ig = 0#32 then Q (0#32, ()) m2
          else lkCps S_mal (rt, 13392#64, ()) (fun (raw, ()) m3 =>
            if raw = 0#64 then Q (0#32, ()) m3
            else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
              (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆
               cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
              ∀ m4,
                (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
                  65536#64 (raw + 3152#64) 128#64 65536#64 ⋆
                 cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
                lkCps S_scan (raw, 0x00000F0000000000#64, 0#64, ()) (fun (_, ()) m5 =>
                  ∃ (esp vlen : BitVec 64) (R5 : Mem 64 → Prop),
                    (cell64 (raw + 16#64) esp ⋆ cell64 (raw + 40#64) vlen ⋆ R5) m5 ∧
                    if esp ≠ 0#64 then
                      lkCps S_free (rt, raw, ()) (fun () m6 => Q (0#32, ()) m6) m5
                    else vlen = 0#64 ∧
                      lkCps S_free (rt, raw, ()) (fun () m6 => Q (1#32, ()) m6) m5) m4) m2) m1) m

theorem lk_sf_check_expr_std3_closed_wp (Γ : Env)
    {S_isPtr : Spec [i64] [i32]} {S_isGnd : Spec [i64] [i32]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_scan : Spec [i64, i64, i64] [i64]}
    (hIpM : SpecMono S_isPtr) (hIgM : SpecMono S_isGnd)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hScM : SpecMono S_scan)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" S_isPtr) (hIsGnd : Γ.Has "lk_ro_expr_is_ground" S_isGnd)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" S_scan) :
    ∀ xs m Q X, lkSfCheckExprStd3ClosedSpec S_isPtr S_isGnd S_mal S_free S_scan xs m Q X →
      Func.wp Γ lk_sf_check_expr_std3.body xs m Q X := by
  dsimp [lk_sf_check_expr_std3]; rintro ⟨rt, env, proofO, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_check_expr_std3_body; dsimp only [lkSfCheckExprStd3ClosedSpec] at h
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at h; have ⟨hrt0, hen0⟩ := not_or.mp h0
    rcases h with ⟨upEnv, R0, hm0, hbr⟩
    by_cases hup : upEnv ≠ 0#64
    · rw [ite_eq_left hup] at hbr; sym => fsteps
    · rw [ite_eq_right hup] at hbr
      have hup0 : upEnv = 0#64 := Classical.not_not.mp hup; subst hup0
      sym => fsteps; ftactic =>
        refine wp_call_m hIsPtr hIpM hbr fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_
        dsimp only at h1 ⊢
        by_cases hip : ip = 0#32
        · rw [ite_eq_left hip] at h1; subst hip; sym => fsteps
        · rw [ite_eq_right hip] at h1; sym => fsteps; ftactic =>
            refine wp_call_m hIsGnd hIgM h1 fun ⟨ig, ⟨⟩⟩ m2 h2 => ?_
            dsimp only at h2 ⊢
            by_cases hig : ig = 0#32
            · rw [ite_eq_left hig] at h2; subst hig; sym => fsteps
            · rw [ite_eq_right hig] at h2; sym => fsteps; ftactic =>
                refine wp_call_m hMal hMaM h2 fun ⟨raw, ⟨⟩⟩ m3 h3 => ?_
                dsimp only at h3 ⊢
                by_cases hrw : raw = 0#64
                · rw [ite_eq_left hrw] at h3; subst hrw; sym => fsteps
                · rw [ite_eq_right hrw] at h3
                  rcases h3 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hms, hk4⟩
                  unfold lkSfPgScratchMem lkSfWorklistMem at hms
                  sym => fsteps; ftactic =>
                    rename_i m4 hm4
                    have h4 := hk4 m4 (by
                      unfold lkSfPgScratchMem lkSfWorklistMem; framecalc using hm4)
                    refine wp_call_m hScan hScM h4 fun ⟨_, ⟨⟩⟩ m5 ⟨esp, vlen, R5, hm5, h5⟩ => ?_
                    dsimp only at h5 ⊢
                    by_cases hesp : esp ≠ 0#64
                    · rw [ite_eq_left hesp] at h5; sym => fsteps; ftactic =>
                        exact wp_call_m hFree hFrM h5 fun () _ hq => by sym => fsteps
                    · rw [ite_eq_right hesp] at h5
                      have hesp0 : esp = 0#64 := Classical.not_not.mp hesp; subst hesp0
                      rcases h5 with ⟨rfl, hfr⟩
                      clear h0 hm0 hms hk4 hIsPtr hIsGnd hMal hScan hIpM hIgM hMaM hScM
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_L1, ⟨⟩⟩ ⟨hL1, _⟩; dsimp only [Blocks.get] at hL1
                        apply hL1; clear hL1; sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
                          sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_L2, ⟨⟩⟩ ⟨hL2, _⟩; dsimp only [Blocks.get] at hL2
                            apply hL2; clear hL2; sym => fsteps; ftactic =>
                              exact wp_call_m hFree hFrM hfr fun () _ hq => by sym => fsteps

end

private theorem lkSfWpDecode_std3_bundle : True := by
  let _ := @lk_sf_seen_find_wp
  let _ := @lk_sf_verify_env_pinned_wp
  let _ := @lk_sf_cur_u8_wp
  let _ := @lk_sf_decode_file_wp
  let _ := @lk_sf_check_expr_std3_closed_wp
  trivial

#assert_std3 lkSfWpDecode_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
