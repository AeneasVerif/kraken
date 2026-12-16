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
# FrameCalc V2.10 WPs for Direct-`LkEnv` Gates & Binary Cursors (`SingleFile/WpDecode`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`C191`-clean, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`) verification of `SingleFile/Decode.lean`:
1. `lk_sf_seen_find_wp`: linear membership loop WP (`wp_while_record_mem`).
2. `lk_sf_verify_env_pinned_wp`: full direct-`LkEnv` pin-verification loop WP
   (`wp_while_record_mem`) proving fail-closed on null `rt`/`env`/`pins`, `env->upstream_env != 0`,
   `num_pins == 0`, OOM, unknown constant (`lk_sf_env_find_local == 0`), or pin mismatch
   (`lk_ro_check_pin_entry == 0`), and freeing the 2072-byte worklist on every exit.
3. `lk_sf_cur_u8_wp`, `lk_sf_cur_u32_wp`, & `lk_sf_cur_u64_wp`: bounds-checked flat LE binary
   cursor WPs proving overflow-safe bounds checks and exact LE byte assembly.
4. `lk_sf_check_canon_std3_axiom_wp`: canonical `<= std3` axiom verifier dispatch WP proving
   fail-closed rejection of non-`axInfo`, `isUnsafe != 0`, wrong `levelParams` arity, non-`std3`
   axiom names, and exact delegation to `lk_sf_check_{propext,quot_sound,choice}_type`.
5. `lk_sf_dfs_push_deps_wp` & `lk_sf_dfs_scan_cinfo_wp`: Phase-2 inner dependency-push loop WP
   (`wp_while_record_mem`: `lk_sf_seen_find`, gray-node cycle detection, capacity bounds) and
   per-declaration scan WP (`lk_ro_enqueue_cinfo_names`, `lk_ro_push_cinfo_exprs`, monomorphic
   `dmask`, `lk_ro_scan_expr_stk`, `lk_sf_dfs_push_deps`).
6. `lk_sf_check_expr_std3_wp`: FULL direct-`LkEnv` `<= std3` + 3-color cycle-detecting proof-term
   gate WP covering Phase 1 AND **BOTH Phase-2 DFS loops** (`wp_while_record_mem`, NO `vlen = 0`
   restriction!) — verifying `lk_sf_env_find_local`, `lk_ro_cinfo_is_safe_decl`, `lk_ro_name_eq`,
   `lk_sf_check_canon_std3_axiom`, `lk_ro_name_is_std_quot` (`Quot` & anti-shadowing), gray-node
   cycle rejection, post-order close marking, `lk_sf_dfs_scan_cinfo`, and `c0_mheap_free` on every
   exit.

**Candid Deferred Scope (Wave 4f-1):** The remaining `Decode.lean` helpers — canonical-axiom AST
leaf predicates (`lk_sf_{name,lvl,expr}_is_*`, `lk_sf_check_{propext,choice,quot_sound}_type`),
CoreVM runner (`lk_sf_nat_from_sized_bytes`, `lk_sf_corevm_exec_cb`), and binary stream parsers
(`lk_sf_free_obj_array`, `lk_sf_alloc_zero_u64s`, `lk_sf_dec_*`, `lk_sf_free_mode_v_spec`,
`lk_sf_opt_table_get`, `lk_sf_decode_file`, `lk_sf_decode_mode_v_blob`) — are deferred to Wave 4f-1.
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

/-- Pure FNV-1a 64-bit content-digest step over one `LkSfPinEntry` `(name_obj, expected_cinfo,
pin_kind)`. -/
@[expose] def lkSfPinsDigestStep (acc : BitVec 64)
    (e : BitVec 64 × BitVec 64 × BitVec 32) : BitVec 64 :=
  let a1 := (acc ^^^ e.1) * 0x00000100000001B3#64
  let a2 := (a1 ^^^ e.2.1) * 0x00000100000001B3#64
  (a2 ^^^ e.2.2.zeroExtend 64) * 0x00000100000001B3#64

/-- Pure FNV-1a 64-bit accumulator fold over a list of `LkSfPinEntry` triples. -/
@[expose] def lkSfPinsDigestAux (acc : BitVec 64) :
    List (BitVec 64 × BitVec 64 × BitVec 32) → BitVec 64
  | [] => acc
  | e :: rest => lkSfPinsDigestAux (lkSfPinsDigestStep acc e) rest

/-- Non-zero 64-bit content digest over `(pinsPtr, pins[0..numPins-1])` used as `EnvPinned`
cache key in `lk_sf_verify_env_pinned` (prevents pointer-reuse collisions). -/
@[expose] def lkSfPinsDigest (pinsPtr : BitVec 64)
    (ps : List (BitVec 64 × BitVec 64 × BitVec 32)) : BitVec 64 :=
  lkSfPinsDigestAux (0xCBF29CE484222325#64 ^^^ pinsPtr) ps ||| 1#64

/-- Read-only spatial witness that `pins[idx..]` stores `ps` at 32-byte stride. -/
@[expose] def lkSfPinEntriesAt (pinsPtr : BitVec 64) :
    Nat → List (BitVec 64 × BitVec 64 × BitVec 32) → Mem 64 → Prop
  | _, [], _ => True
  | idx, (nm, expCi, pk) :: rest, m =>
    (∃ Rp, (cell64 (pinsPtr + BitVec.ofNat 64 (idx * 32)) nm ⋆
            cell64 (pinsPtr + BitVec.ofNat 64 (idx * 32) + 8#64) expCi ⋆
            cell (t := i32) (pinsPtr + BitVec.ofNat 64 (idx * 32) + 16#64) pk ⋆ Rp) m) ∧
    lkSfPinEntriesAt pinsPtr (idx + 1) rest m

private theorem lkSfPinEntriesAt_get {pinsPtr : BitVec 64}
    {ps : List (BitVec 64 × BitVec 64 × BitVec 32)} {m : Mem 64} {base i : Nat}
    (h : lkSfPinEntriesAt pinsPtr base ps m) (hi : i < ps.length) :
    ∃ Rp, (cell64 (pinsPtr + BitVec.ofNat 64 ((base + i) * 32)) ps[i].1 ⋆
           cell64 (pinsPtr + BitVec.ofNat 64 ((base + i) * 32) + 8#64) ps[i].2.1 ⋆
           cell (t := i32) (pinsPtr + BitVec.ofNat 64 ((base + i) * 32) + 16#64) ps[i].2.2 ⋆
           Rp) m := by
  induction ps generalizing base i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih h.2 (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Slow-path continuation of `lk_sf_verify_env_pinned`: allocates 2072-byte worklist, checks
every pin entry, frees the worklist, and caches `(pinKey, numPins)` on success when `pinKey ≠ 0`. -/
@[expose] def lkSfVerifyEnvPinnedSlow
    (S_pinSet : Spec [i64, i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_find : Spec [i64, i64, i64] [i64]) (S_chkPin : Spec [i64, i64, i32, i64] [i32])
    (rt env pins numPins pinKey : BitVec 64) (mS : Mem 64) (Q : Post [i32]) : Prop :=
  lkCps S_mal (rt, 2072#64, ()) (fun (raw, ()) m1 =>
    if raw = 0#64 then Q (0#32, ()) m1
    else ∃ (w0 w1 w2 : BitVec 64) (Rw : Mem 64 → Prop),
      (lkSfWorklistMem raw w0 w1 w2 ⋆ Rw) m1 ∧
      ∀ m2, (lkSfWorklistMem raw (raw + 24#64) 128#64 65536#64 ⋆ Rw) m2 →
        ∃ (ps : List (BitVec 64 × BitVec 64 × BitVec 32)),
          ps.length = numPins.toNat ∧ numPins.toNat * 32 < 2 ^ 64 ∧
          lkSfPinLoopSpec S_find S_chkPin env pins raw 0 ps m2 (fun (ok, ()) m3 =>
            lkCps S_free (rt, raw, ()) (fun () m4 =>
              if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
                lkCps S_pinSet (env, pinKey, numPins, ()) (fun () m5 => Q (ok, ()) m5) m4
              else Q (ok, ()) m4) m3)) mS

/-- Full CPS contract for `lk_sf_verify_env_pinned(rt, env, pins, num_pins)`:
fail-closed on null `rt`/`env`/`pins`, `env->upstream_env ≠ 0`, `num_pins == 0`, OOM, missing
constant in `env`, or any pin mismatch; supports content-hashed monotonic pin-cache hit/set when
`clean_valid ≠ 0 ∧ num_pins ≤ 65535`; frees the 2072-byte worklist on every exit! -/
@[expose] def lkSfVerifyEnvPinnedSpec
    (S_cleanValid : Spec [i64] [i32])
    (S_pinHit : Spec [i64, i64, i64] [i32]) (S_pinSet : Spec [i64, i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_find : Spec [i64, i64, i64] [i64]) (S_chkPin : Spec [i64, i64, i32, i64] [i32]) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, env, pins, numPins, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 then Q (0#32, ()) m
    else ∃ (upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ R0) m ∧
      if upEnv ≠ 0#64 then Q (0#32, ()) m
      else if pins = 0#64 ∨ numPins = 0#64 then Q (0#32, ()) m
      else
        lkCps S_cleanValid (env, ()) (fun (cv, ()) m0 =>
          if cv ≠ 0#32 ∧ numPins.ule 65535#64 = true then
            ∃ (ps0 : List (BitVec 64 × BitVec 64 × BitVec 32)),
              ps0.length = numPins.toNat ∧ lkSfPinEntriesAt pins 0 ps0 m0 ∧
              let pkey := lkSfPinsDigest pins ps0
              lkCps S_pinHit (env, pkey, numPins, ()) (fun (hit, ()) m0b =>
                if hit ≠ 0#32 then Q (1#32, ()) m0b
                else lkSfVerifyEnvPinnedSlow S_pinSet S_mal S_free S_find S_chkPin
                  rt env pins numPins pkey m0b Q) m0
          else lkSfVerifyEnvPinnedSlow S_pinSet S_mal S_free S_find S_chkPin
            rt env pins numPins 0#64 m0 Q) m

theorem lk_sf_verify_env_pinned_wp (Γ : Env)
    {S_cleanValid : Spec [i64] [i32]}
    {S_pinHit : Spec [i64, i64, i64] [i32]} {S_pinSet : Spec [i64, i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_find : Spec [i64, i64, i64] [i64]} {S_chkPin : Spec [i64, i64, i32, i64] [i32]}
    (hCvM : SpecMono S_cleanValid) (hPhM : SpecMono S_pinHit) (hPsM : SpecMono S_pinSet)
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free)
    (hFi : SpecMono S_find) (hCp : SpecMono S_chkPin)
    (hCleanValid : Γ.Has "lk_env_clean_valid" S_cleanValid)
    (hPinHit : Γ.Has "lk_env_pins_cache_hit" S_pinHit)
    (hPinSet : Γ.Has "lk_env_pins_cache_set" S_pinSet)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hFind : Γ.Has "lk_sf_env_find_local" S_find)
    (hChkPin : Γ.Has "lk_ro_check_pin_entry" S_chkPin) :
    ∀ xs m Q X,
      lkSfVerifyEnvPinnedSpec S_cleanValid S_pinHit S_pinSet S_mal S_free S_find S_chkPin xs m Q X →
      Func.wp Γ lk_sf_verify_env_pinned.body xs m Q X := by
  dsimp [lk_sf_verify_env_pinned]; rintro ⟨rt, env, pins, numPins, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_verify_env_pinned_body; dsimp only [lkSfVerifyEnvPinnedSpec] at h
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h; have ⟨hrt0, hen0⟩ := not_or.mp h0
  rcases h with ⟨upEnv, R0, hm0, hbr⟩
  by_cases hup : upEnv ≠ 0#64; · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hup; subst hup0
  by_cases hpn : pins = 0#64 ∨ numPins = 0#64
  · rw [ite_eq_left hpn] at hbr
    rcases hpn with rfl | rfl
    · sym => fsteps
    · by_cases hp0 : pins = 0#64; · subst hp0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hpn] at hbr; have ⟨hp0, hn0⟩ := not_or.mp hpn
  sym => fsteps_nogrp; ftactic =>
  rintro ⟨_Jkey, ⟨⟩⟩ ⟨hJkey, _⟩; dsimp only [Blocks.get] at hJkey
  have hAfterKey : ∀ (pinKey : BitVec 64) (mS : Mem 64),
      lkSfVerifyEnvPinnedSlow S_pinSet S_mal S_free S_find S_chkPin
        rt env pins numPins pinKey mS Q →
      _Jkey (pinKey, ()) mS := by
    intro pinKey mS hSlow; apply hJkey; dsimp only [vals, Arg.val]
    dsimp only [lkSfVerifyEnvPinnedSlow] at hSlow
    sym => fsteps; ftactic =>
    refine wp_call_m hMal hMa hSlow fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hrw : raw = 0#64; · rw [ite_eq_left hrw] at h1; subst hrw; sym => fsteps
    rw [ite_eq_right hrw] at h1; rcases h1 with ⟨w0, w1, w2, Rw, hmw, hk2⟩
    unfold lkSfWorklistMem at hmw
    sym => fsteps; ftactic =>
    rename_i m2 hm2
    obtain ⟨ps, hlen, hfit, hlp⟩ := hk2 m2 (by unfold lkSfWorklistMem; framecalc using hm2)
    let Kfin : Post [i32] := fun r m3 =>
      lkCps (as := [i64, i64]) (bs := []) S_free (rt, raw, PUnit.unit)
        (fun _ m4 =>
          if r.1 ≠ 0#32 ∧ pinKey ≠ 0#64 then
            lkCps (as := [i64, i64, i64]) (bs := []) S_pinSet (env, pinKey, numPins, PUnit.unit)
              (fun _ m5 => Q (r.1, PUnit.unit) m5) m4
          else Q (r.1, PUnit.unit) m4) m3
    sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
      (fun i => (i, ())) (fun i => numPins.toNat - i.toNat)
      (fun i ml => i.toNat ≤ numPins.toNat ∧
        lkSfPinLoopSpec S_find S_chkPin env pins raw i.toNat (ps.drop i.toNat) ml Kfin)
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
      rw [hdrop] at hcur; rcases hcur with ⟨⟨Rp, hcell⟩, hstep⟩
      have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) :=
        bv64_mul_eq i 32 (by decide) (by omega)
      have hcell1 : (cell64 (pins + i * 32#64) ps[i.toNat].1 ⋆ Rp) ml := by rw [hm32]; exact hcell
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
        refine wp_call_m hFree hFr hA fun () m4 h4 => ?_
        rw [ite_eq_right (fun h => h.1 rfl)] at h4; sym => fsteps
      rw [ite_eq_right hgc] at hA; rcases hA with ⟨⟨Rp1, hcellA⟩, hchk⟩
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
        refine wp_call_m hFree hFr hB fun () m4 h4 => ?_
        rw [ite_eq_right (fun h => h.1 rfl)] at h4; sym => fsteps
      rw [ite_eq_right hpk] at hB
      have hnext := ih (i + 1#64) mB (by rw [hi1]; omega)
        ⟨by rw [hi1]; omega, by rw [hi1]; exact hB⟩
      clear ih; sym => fsteps
    · have hult : i.ult numPins = false := by simp [BitVec.ult, hilt]
      have hnil : ps.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil] at hcur; dsimp only [lkSfPinLoopSpec] at hcur; clear ih
      sym => fsteps; ftactic =>
      refine wp_call_m hFree hFr hcur fun () m4 h4 => ?_
      by_cases hpk : pinKey ≠ 0#64
      · rw [ite_eq_left ⟨by decide, hpk⟩] at h4
        sym => fsteps; ftactic =>
          exact wp_call_m hPinSet hPsM h4 fun () _ hq => by sym => fsteps
      · rw [ite_eq_right (fun h => hpk h.2)] at h4
        have hpk0 : pinKey = 0#64 := Classical.not_not.mp hpk; subst hpk0; sym => fsteps
  clear hJkey hMal hFree hFind hChkPin hPinSet hMa hFr hFi hCp hPsM
  sym => fsteps; ftactic =>
  refine wp_call_m hCleanValid hCvM hbr fun ⟨cv, ⟨⟩⟩ m0 h0b => ?_
  clear hbr; dsimp only at h0b ⊢
  by_cases hcond : cv ≠ 0#32 ∧ numPins.ule 65535#64 = true
  · rw [ite_eq_left hcond] at h0b
    have ⟨hcv, hle⟩ := hcond
    have hnumLe : numPins.toNat ≤ 65535 := by simpa [BitVec.ule] using hle
    rcases h0b with ⟨ps0, hlen0, hent0, hhit⟩
    sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => numPins.toNat - s.2.toNat)
      (fun s => s.2.toNat ≤ numPins.toNat ∧
        lkSfPinsDigestAux s.1 (ps0.drop s.2.toNat) =
          lkSfPinsDigestAux (0xCBF29CE484222325#64 ^^^ pins) ps0)
      (fun _ => Eq m0) emp
      (fun _L hL => by
        dsimp only [wp, vals, Arg.val]
        exact hL (0xCBF29CE484222325#64 ^^^ pins, 0#64) m0
          ⟨Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
      fun _L ⟨acc, hi⟩ m1 ⟨hile, hdig⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hile hdig ⊢
    by_cases hilt : hi.toNat < numPins.toNat
    · have hult : hi.ult numPins = true := by simp [BitVec.ult, hilt]
      have hdi : hi.toNat < ps0.length := by omega
      have hdrop : ps0.drop hi.toNat = ps0[hi.toNat] :: ps0.drop (hi.toNat + 1) :=
        List.drop_eq_getElem_cons hdi
      obtain ⟨Rp, hcell⟩ := lkSfPinEntriesAt_get hent0 hdi
      have hm32 : hi * 32#64 = BitVec.ofNat 64 (hi.toNat * 32) :=
        bv64_mul_eq hi 32 (by decide) (by omega)
      have hcell1 : (cell64 (pins + hi * 32#64) ps0[hi.toNat].1 ⋆
          cell64 (pins + hi * 32#64 + 8#64) ps0[hi.toNat].2.1 ⋆
          cell (t := i32) (pins + hi * 32#64 + 16#64) ps0[hi.toNat].2.2 ⋆ Rp) m0 := by
        simpa [hm32] using hcell
      clear hcell
      have hi1 : (hi + 1#64).toNat = hi.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      rw [hdrop] at hdig; dsimp only [lkSfPinsDigestAux, lkSfPinsDigestStep] at hdig
      have hnext := ih (lkSfPinsDigestStep acc ps0[hi.toNat], hi + 1#64) m0
        (by dsimp only; rw [hi1]; omega)
        ⟨by dsimp only; rw [hi1]; omega, by dsimp only [lkSfPinsDigestStep]; rw [hi1]; exact hdig⟩
        (by rw [sep_emp])
      clear ih; sym => fsteps
    · have hult : hi.ult numPins = false := by simp [BitVec.ult, hilt]
      have hnil : ps0.drop hi.toNat = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil] at hdig; dsimp only [lkSfPinsDigestAux] at hdig
      clear ih; sym => fsteps; ftactic =>
      have hkeyEq : (acc ||| (1 : BitVec 64)) = lkSfPinsDigest pins ps0 := by
        unfold lkSfPinsDigest; rw [hdig]; rfl
      dsimp only; rw [hkeyEq]
      refine wp_call_m hPinHit hPhM hhit fun ⟨hit, ⟨⟩⟩ m0b h0c => ?_
      dsimp only at h0c ⊢
      by_cases hht : hit ≠ 0#32; · rw [ite_eq_left hht] at h0c; sym => fsteps
      rw [ite_eq_right hht] at h0c
      have hht0 : hit = 0#32 := Classical.not_not.mp hht; subst hht0
      have hgo := hAfterKey (lkSfPinsDigest pins ps0) m0b h0c; clear hAfterKey; sym => fsteps
  · rw [ite_eq_right hcond] at h0b
    have hgo := hAfterKey 0#64 m0 h0b; clear hAfterKey
    by_cases hcv : cv = 0#32
    · subst hcv; sym => fsteps
    · have hgt : numPins.ule 65535#64 = false :=
        Bool.eq_false_iff.mpr fun hle => hcond ⟨hcv, hle⟩
      sym => fsteps

/-! ## 3. Flat Binary Cursor WPs (`lk_sf_cur_u8`, `lk_sf_cur_u32`, `lk_sf_cur_u64`) -/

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

@[expose] def lkSfCurU32Spec : Spec [i64] [i32] :=
  fun (c, ()) m Q _ =>
    ∃ (buf len pos : BitVec 64) (err pad : BitVec 32) (R : Mem 64 → Prop),
      (lkSfCursorMem c buf len pos err pad ⋆ R) m ∧
      if err ≠ 0#32 ∨ len.ult pos = true ∨ (len - pos).ult 4#64 = true then
        ∀ m', (lkSfCursorMem c buf len pos 1#32 pad ⋆ R) m' → Q (0#32, ()) m'
      else ∃ (b0 b1 b2 b3 : BitVec 8) (Rb : Mem 64 → Prop),
        (cell (t := i8) (buf + pos) b0 ⋆
         cell (t := i8) (buf + (pos + 1#64)) b1 ⋆
         cell (t := i8) (buf + (pos + 2#64)) b2 ⋆
         cell (t := i8) (buf + (pos + 3#64)) b3 ⋆ Rb) m ∧
        let v := b0.setWidth 32 ||| (b1.setWidth 32 <<< 8#32) |||
          (b2.setWidth 32 <<< 16#32) ||| (b3.setWidth 32 <<< 24#32)
        ∀ m', (lkSfCursorMem c buf len (pos + 4#64) err pad ⋆ R) m' → Q (v, ()) m'

theorem lk_sf_cur_u32_wp (Γ : Env) :
    ∀ xs m Q X, lkSfCurU32Spec xs m Q X → Func.wp Γ lk_sf_cur_u32.body xs m Q X := by
  dsimp [lk_sf_cur_u32]; rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, len, pos, err, pad, R, hm, hbr⟩
  unfold Func.wp lk_sf_cur_u32_body; unfold lkSfCursorMem at hm
  by_cases hbad : err ≠ 0#32 ∨ len.ult pos = true ∨ (len - pos).ult 4#64 = true
  · rw [ite_eq_left hbad] at hbr
    rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
    have hErr : _J () m := by
      apply hJ; sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc
    clear hJ
    rcases hbad with he | hgt | hlt
    · sym => fsteps
    · by_cases he : err ≠ 0#32
      · sym => fsteps
      · have he0 : err = 0#32 := Classical.not_not.mp he; subst he0; sym => fsteps
    · by_cases he : err ≠ 0#32
      · sym => fsteps
      · have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
        by_cases hgt : len.ult pos = true
        · sym => fsteps
        · have hgtf : len.ult pos = false := Bool.eq_false_iff.mpr hgt; sym => fsteps
  · rw [ite_eq_right hbad] at hbr
    have ⟨hen, hrest⟩ := not_or.mp hbad
    have ⟨hgtn, hltn⟩ := not_or.mp hrest
    have he0 : err = 0#32 := Classical.not_not.mp hen; subst he0
    have hgtf : len.ult pos = false := Bool.eq_false_iff.mpr hgtn
    have hltf : (len - pos).ult 4#64 = false := Bool.eq_false_iff.mpr hltn
    rcases hbr with ⟨b0, b1, b2, b3, Rb, hmb, hk⟩
    rintro ⟨_J, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc

@[expose] def lkSfCurU64Spec : Spec [i64] [i64] :=
  fun (c, ()) m Q _ =>
    ∃ (buf len pos : BitVec 64) (err pad : BitVec 32) (R : Mem 64 → Prop),
      (lkSfCursorMem c buf len pos err pad ⋆ R) m ∧
      if err ≠ 0#32 ∨ len.ult pos = true ∨ (len - pos).ult 8#64 = true then
        ∀ m', (lkSfCursorMem c buf len pos 1#32 pad ⋆ R) m' → Q (0#64, ()) m'
      else ∃ (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (Rb : Mem 64 → Prop),
        (cell (t := i8) (buf + pos) b0 ⋆
         cell (t := i8) (buf + (pos + 1#64)) b1 ⋆
         cell (t := i8) (buf + (pos + 2#64)) b2 ⋆
         cell (t := i8) (buf + (pos + 3#64)) b3 ⋆
         cell (t := i8) (buf + (pos + 4#64)) b4 ⋆
         cell (t := i8) (buf + (pos + 5#64)) b5 ⋆
         cell (t := i8) (buf + (pos + 6#64)) b6 ⋆
         cell (t := i8) (buf + (pos + 7#64)) b7 ⋆ Rb) m ∧
        let v := b0.setWidth 64 ||| (b1.setWidth 64 <<< 8#64) |||
          (b2.setWidth 64 <<< 16#64) ||| (b3.setWidth 64 <<< 24#64) |||
          (b4.setWidth 64 <<< 32#64) ||| (b5.setWidth 64 <<< 40#64) |||
          (b6.setWidth 64 <<< 48#64) ||| (b7.setWidth 64 <<< 56#64)
        ∀ m', (lkSfCursorMem c buf len (pos + 8#64) err pad ⋆ R) m' → Q (v, ()) m'

theorem lk_sf_cur_u64_wp (Γ : Env) :
    ∀ xs m Q X, lkSfCurU64Spec xs m Q X → Func.wp Γ lk_sf_cur_u64.body xs m Q X := by
  dsimp [lk_sf_cur_u64]; rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, len, pos, err, pad, R, hm, hbr⟩
  unfold Func.wp lk_sf_cur_u64_body; unfold lkSfCursorMem at hm
  by_cases hbad : err ≠ 0#32 ∨ len.ult pos = true ∨ (len - pos).ult 8#64 = true
  · rw [ite_eq_left hbad] at hbr
    rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
    have hErr : _J () m := by
      apply hJ; sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc
    clear hJ
    rcases hbad with he | hgt | hlt
    · sym => fsteps
    · by_cases he : err ≠ 0#32
      · sym => fsteps
      · have he0 : err = 0#32 := Classical.not_not.mp he; subst he0; sym => fsteps
    · by_cases he : err ≠ 0#32
      · sym => fsteps
      · have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
        by_cases hgt : len.ult pos = true
        · sym => fsteps
        · have hgtf : len.ult pos = false := Bool.eq_false_iff.mpr hgt; sym => fsteps
  · rw [ite_eq_right hbad] at hbr
    have ⟨hen, hrest⟩ := not_or.mp hbad
    have ⟨hgtn, hltn⟩ := not_or.mp hrest
    have he0 : err = 0#32 := Classical.not_not.mp hen; subst he0
    have hgtf : len.ult pos = false := Bool.eq_false_iff.mpr hgtn
    have hltf : (len - pos).ult 8#64 = false := Bool.eq_false_iff.mpr hltn
    rcases hbr with ⟨b0, b1, b2, b3, b4, b5, b6, b7, Rb, hmb, hk⟩
    rintro ⟨_J, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic => unfold lkSfCursorMem; framecalc

/-! ## 4. `lk_sf_check_canon_std3_axiom_wp` (Canonical `std3` Axiom Dispatcher WP) -/

/-- Bundled callee specs for `lk_sf_check_canon_std3_axiom`. -/
structure LkSfCanonAxSpecs where
  S_isPtr : Spec [i64] [i32]
  S_tag : Spec [i64] [i32]
  S_cget : Spec [i64, i32] [i64]
  S_u8 : Spec [i64, i32] [i32]
  S_str1 : Spec [i64, i64, i64, i64] [i32]
  S_str2 : Spec [i64, i64, i64, i64, i64, i64] [i32]
  S_propext : Spec [i64] [i32]
  S_quot : Spec [i64, i64] [i32]
  S_choice : Spec [i64, i64] [i32]

@[expose] def lkSfCheckCanonStd3AxiomSpec (C : LkSfCanonAxSpecs) : Spec [i64] [i32] :=
  fun (ciO, ()) m Q _ =>
    lkCps C.S_isPtr (ciO, ()) (fun (ip0, ()) m1 =>
      if ip0 = 0#32 then Q (0#32, ()) m1
      else lkCps C.S_tag (ciO, ()) (fun (tg0, ()) m2 =>
        if tg0 ≠ 0#32 then Q (0#32, ()) m2
        else lkCps C.S_cget (ciO, 0#32, ()) (fun (v, ()) m3 =>
          lkCps C.S_isPtr (v, ()) (fun (ipv, ()) m4 =>
            if ipv = 0#32 then Q (0#32, ()) m4
            else lkCps C.S_u8 (v, 8#32, ()) (fun (iu, ()) m5 =>
              if iu ≠ 0#32 then Q (0#32, ()) m5
              else lkCps C.S_cget (v, 0#32, ()) (fun (cval, ()) m6 =>
                lkCps C.S_isPtr (cval, ()) (fun (ipc, ()) m7 =>
                  if ipc = 0#32 then Q (0#32, ()) m7
                  else lkCps C.S_cget (cval, 0#32, ()) (fun (nm, ()) m8 =>
                    lkCps C.S_cget (cval, 1#32, ()) (fun (lps, ()) m9 =>
                      lkCps C.S_cget (cval, 2#32, ()) (fun (ty, ()) m10 =>
                        lkCps C.S_str1 (nm, 8#64, 0x00747865706F7270#64, 0#64, ())
                          (fun (isP, ()) m11 =>
                          if isP ≠ 0#32 then
                            if lps ≠ 1#64 then Q (0#32, ()) m11
                            else lkCps C.S_propext (ty, ()) Q m11
                          else lkCps C.S_isPtr (lps, ()) (fun (ipl, ()) m12 =>
                            if ipl = 0#32 then Q (0#32, ()) m12
                            else lkCps C.S_tag (lps, ()) (fun (ltg, ()) m13 =>
                              if ltg ≠ 1#32 then Q (0#32, ()) m13
                              else lkCps C.S_cget (lps, 1#32, ()) (fun (tl, ()) m14 =>
                                if tl ≠ 1#64 then Q (0#32, ()) m14
                                else lkCps C.S_cget (lps, 0#32, ()) (fun (uNm, ()) m15 =>
                                  lkCps C.S_isPtr (uNm, ()) (fun (ipu, ()) m16 =>
                                    if ipu = 0#32 then Q (0#32, ()) m16
                                    else lkCps C.S_str2 (nm, 5#64, 0x00000000746F7551#64, 0#64,
                                        6#64, 0x000000646E756F73#64, ()) (fun (isQ, ()) m17 =>
                                      if isQ ≠ 0#32 then lkCps C.S_quot (ty, uNm, ()) Q m17
                                      else lkCps C.S_str2 (nm, 10#64, 0x6163697373616C43#64,
                                          0x000000000000006C#64, 7#64,
                                          0x00006563696F6863#64, ()) (fun (isC, ()) m18 =>
                                        if isC ≠ 0#32 then lkCps C.S_choice (ty, uNm, ()) Q m18
                                        else Q (0#32, ()) m18) m17) m16) m15) m14) m13) m12)
                        m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lk_sf_check_canon_std3_axiom_wp (Γ : Env) (C : LkSfCanonAxSpecs)
    (hIpM : SpecMono C.S_isPtr) (hTgM : SpecMono C.S_tag) (hCgM : SpecMono C.S_cget)
    (hU8M : SpecMono C.S_u8) (hS1M : SpecMono C.S_str1) (hS2M : SpecMono C.S_str2)
    (hPrM : SpecMono C.S_propext) (hQuM : SpecMono C.S_quot) (hChM : SpecMono C.S_choice)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" C.S_isPtr) (hTag : Γ.Has "lk_ro_obj_tag" C.S_tag)
    (hCget : Γ.Has "lk_ro_ctor_get" C.S_cget) (hU8 : Γ.Has "lk_ro_ctor_get_u8" C.S_u8)
    (hStr1 : Γ.Has "lk_sf_name_is_str1" C.S_str1) (hStr2 : Γ.Has "lk_sf_name_is_str2" C.S_str2)
    (hProp : Γ.Has "lk_sf_check_propext_type" C.S_propext)
    (hQuot : Γ.Has "lk_sf_check_quot_sound_type" C.S_quot)
    (hChoice : Γ.Has "lk_sf_check_choice_type" C.S_choice) :
    ∀ xs m Q X, lkSfCheckCanonStd3AxiomSpec C xs m Q X →
      Func.wp Γ lk_sf_check_canon_std3_axiom.body xs m Q X := by
  dsimp [lk_sf_check_canon_std3_axiom]; rintro ⟨ciO, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_check_canon_std3_axiom_body; dsimp only [lkSfCheckCanonStd3AxiomSpec] at h
  refine wp_call_m hIsPtr hIpM h fun ⟨ip0, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : ip0 = 0#32
  · rw [ite_eq_left h0] at h1; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hTag hTgM h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases ht : tg0 ≠ 0#32
      · rw [ite_eq_left ht] at h2; sym => fsteps
      · rw [ite_eq_right ht] at h2
        have ht0 : tg0 = 0#32 := Classical.not_not.mp ht; subst ht0; sym => fsteps; ftactic =>
          refine wp_call_m hCget hCgM h2 fun ⟨v, ⟨⟩⟩ m3 h3 => ?_
          sym => fsteps; ftactic =>
            refine wp_call_m hIsPtr hIpM h3 fun ⟨ipv, ⟨⟩⟩ m4 h4 => ?_
            dsimp only at h4 ⊢
            by_cases hv : ipv = 0#32
            · rw [ite_eq_left hv] at h4; subst hv; sym => fsteps
            · rw [ite_eq_right hv] at h4; sym => fsteps; ftactic =>
                refine wp_call_m hU8 hU8M h4 fun ⟨iu, ⟨⟩⟩ m5 h5 => ?_
                dsimp only at h5 ⊢
                by_cases hiu : iu ≠ 0#32
                · rw [ite_eq_left hiu] at h5; sym => fsteps
                · rw [ite_eq_right hiu] at h5
                  have hiu0 : iu = 0#32 := Classical.not_not.mp hiu; subst hiu0
                  sym => fsteps; ftactic =>
                    refine wp_call_m hCget hCgM h5 fun ⟨cval, ⟨⟩⟩ m6 h6 => ?_
                    sym => fsteps; ftactic =>
                      refine wp_call_m hIsPtr hIpM h6 fun ⟨ipc, ⟨⟩⟩ m7 h7 => ?_
                      dsimp only at h7 ⊢
                      by_cases hc : ipc = 0#32
                      · rw [ite_eq_left hc] at h7; subst hc; sym => fsteps
                      · rw [ite_eq_right hc] at h7; sym => fsteps; ftactic =>
                          refine wp_call_m hCget hCgM h7 fun ⟨nm, ⟨⟩⟩ m8 h8 => ?_
                          sym => fsteps; ftactic =>
                            refine wp_call_m hCget hCgM h8 fun ⟨lps, ⟨⟩⟩ m9 h9 => ?_
                            sym => fsteps; ftactic =>
                              refine wp_call_m hCget hCgM h9 fun ⟨ty, ⟨⟩⟩ m10 h10 => ?_
                              sym => fsteps; ftactic =>
                                refine wp_call_m hStr1 hS1M h10 fun ⟨isP, ⟨⟩⟩ m11 h11 => ?_
                                dsimp only at h11 ⊢
                                by_cases hp : isP ≠ 0#32
                                · rw [ite_eq_left hp] at h11
                                  by_cases hl : lps ≠ 1#64
                                  · rw [ite_eq_left hl] at h11; sym => fsteps
                                  · rw [ite_eq_right hl] at h11
                                    have hl1 : lps = 1#64 := Classical.not_not.mp hl; subst hl1
                                    sym => fsteps; ftactic =>
                                      exact wp_call_m hProp hPrM h11 fun _ _ hq => by sym => fsteps
                                · rw [ite_eq_right hp] at h11
                                  have hp0 : isP = 0#32 := Classical.not_not.mp hp; subst hp0
                                  sym => fsteps; ftactic =>
                                    refine wp_call_m hIsPtr hIpM h11 fun ⟨ipl, ⟨⟩⟩ m12 h12 => ?_
                                    dsimp only at h12 ⊢
                                    by_cases hipl : ipl = 0#32
                                    · rw [ite_eq_left hipl] at h12; subst hipl; sym => fsteps
                                    · rw [ite_eq_right hipl] at h12; sym => fsteps; ftactic =>
                                        refine wp_call_m hTag hTgM h12 fun ⟨ltg, ⟨⟩⟩ m13 h13 => ?_
                                        dsimp only at h13 ⊢
                                        by_cases hlt : ltg ≠ 1#32
                                        · rw [ite_eq_left hlt] at h13; sym => fsteps
                                        · rw [ite_eq_right hlt] at h13
                                          have hlt1 : ltg = 1#32 := Classical.not_not.mp hlt
                                          subst hlt1; sym => fsteps; ftactic =>
                                            refine wp_call_m hCget hCgM h13
                                              fun ⟨tl, ⟨⟩⟩ m14 h14 => ?_
                                            dsimp only at h14 ⊢
                                            by_cases htl : tl ≠ 1#64
                                            · rw [ite_eq_left htl] at h14; sym => fsteps
                                            · rw [ite_eq_right htl] at h14
                                              have htl1 : tl = 1#64 := Classical.not_not.mp htl
                                              subst htl1; sym => fsteps; ftactic =>
                                                refine wp_call_m hCget hCgM h14
                                                  fun ⟨uNm, ⟨⟩⟩ m15 h15 => ?_
                                                sym => fsteps; ftactic =>
                                                  refine wp_call_m hIsPtr hIpM h15
                                                    fun ⟨ipu, ⟨⟩⟩ m16 h16 => ?_
                                                  dsimp only at h16 ⊢
                                                  by_cases hipu : ipu = 0#32
                                                  · rw [ite_eq_left hipu] at h16; subst hipu
                                                    sym => fsteps
                                                  · rw [ite_eq_right hipu] at h16
                                                    sym => fsteps; ftactic =>
                                                      refine wp_call_m hStr2 hS2M h16
                                                        fun ⟨isQ, ⟨⟩⟩ m17 h17 => ?_
                                                      dsimp only at h17 ⊢
                                                      by_cases hq : isQ ≠ 0#32
                                                      · rw [ite_eq_left hq] at h17
                                                        sym => fsteps; ftactic =>
                                                          exact wp_call_m hQuot hQuM h17
                                                            fun _ _ hr => by sym => fsteps
                                                      · rw [ite_eq_right hq] at h17
                                                        have hq0 : isQ = 0#32 :=
                                                          Classical.not_not.mp hq
                                                        subst hq0; sym => fsteps; ftactic =>
                                                          refine wp_call_m hStr2 hS2M h17
                                                            fun ⟨isC, ⟨⟩⟩ m18 h18 => ?_
                                                          dsimp only at h18 ⊢
                                                          by_cases hch : isC ≠ 0#32
                                                          · rw [ite_eq_left hch] at h18
                                                            sym => fsteps; ftactic =>
                                                              exact wp_call_m hChoice hChM h18
                                                                fun _ _ hr => by sym => fsteps
                                                          · rw [ite_eq_right hch] at h18
                                                            have hch0 : isC = 0#32 :=
                                                              Classical.not_not.mp hch
                                                            subst hch0; sym => fsteps

/-! ## 5. `lk_sf_dfs_push_deps_wp` (Phase-2 Inner Dependency-Push Loop WP) -/

/-- Inductive CPS specification of the Phase-2 dependency-push loop in `lk_sf_dfs_push_deps`. -/
@[expose] def lkSfDfsPushLoopSpec (S_sfind : Spec [i64, i64, i64] [i64])
    (raw visLen : BitVec 64) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Post [i32] → Prop
  | 0, seenLen, dfsSp, k, m, K =>
    k.ult visLen = false ∧
    ∃ (oldS oldD : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (raw + 13392#64) oldS ⋆ cell64 (raw + 13400#64) oldD ⋆ R) m ∧
      ∀ m', (cell64 (raw + 13392#64) seenLen ⋆ cell64 (raw + 13400#64) dfsSp ⋆ R) m' →
        K (1#32, ()) m'
  | fuel + 1, seenLen, dfsSp, k, m, K =>
    if k.ult visLen = false then
      ∃ (oldS oldD : BitVec 64) (R : Mem 64 → Prop),
        (cell64 (raw + 13392#64) oldS ⋆ cell64 (raw + 13400#64) oldD ⋆ R) m ∧
        ∀ m', (cell64 (raw + 13392#64) seenLen ⋆ cell64 (raw + 13400#64) dfsSp ⋆ R) m' →
          K (1#32, ()) m'
    else
      ∃ (dep : BitVec 64) (Rd : Mem 64 → Prop),
        (cell64 (raw + 2128#64 + k * 8#64) dep ⋆ Rd) m ∧
        lkCps S_sfind (raw + 5200#64, seenLen, dep, ()) (fun (j, ()) m1 =>
          if j.ult seenLen = true then
            ∃ (st : BitVec 64) (Rs : Mem 64 → Prop),
              (cell64 (raw + 7248#64 + j * 8#64) st ⋆ Rs) m1 ∧
              if st = 1#64 then K (0#32, ()) m1
              else if st = 0#64 then
                if (512#64 : BitVec 64).ule dfsSp = true then K (0#32, ()) m1
                else ∃ (oldStk : BitVec 64) (Rk : Mem 64 → Prop),
                  (cell64 (raw + 9296#64 + dfsSp * 8#64) oldStk ⋆ Rk) m1 ∧
                  ∀ m2, (cell64 (raw + 9296#64 + dfsSp * 8#64) j ⋆ Rk) m2 →
                    lkSfDfsPushLoopSpec S_sfind raw visLen fuel seenLen (dfsSp + 1#64)
                      (k + 1#64) m2 K
              else lkSfDfsPushLoopSpec S_sfind raw visLen fuel seenLen dfsSp (k + 1#64) m1 K
          else
            if (256#64 : BitVec 64).ule seenLen = true ∨ (512#64 : BitVec 64).ule dfsSp = true then
              K (0#32, ()) m1
            else ∃ (oldNm oldSt oldStk : BitVec 64) (Rn : Mem 64 → Prop),
              (cell64 (raw + 5200#64 + seenLen * 8#64) oldNm ⋆
               cell64 (raw + 7248#64 + seenLen * 8#64) oldSt ⋆
               cell64 (raw + 9296#64 + dfsSp * 8#64) oldStk ⋆ Rn) m1 ∧
              ∀ m2,
                (cell64 (raw + 5200#64 + seenLen * 8#64) dep ⋆
                 cell64 (raw + 7248#64 + seenLen * 8#64) 0#64 ⋆
                 cell64 (raw + 9296#64 + dfsSp * 8#64) seenLen ⋆ Rn) m2 →
                lkSfDfsPushLoopSpec S_sfind raw visLen fuel (seenLen + 1#64) (dfsSp + 1#64)
                  (k + 1#64) m2 K) m

@[expose] def lkSfDfsPushDepsSpec (S_sfind : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64] [i32] :=
  fun (raw, visLen, ()) m Q _ =>
    ∃ (seenLen dfsSp : BitVec 64) (R0 : Mem 64 → Prop) (fuel : Nat),
      (cell64 (raw + 13392#64) seenLen ⋆ cell64 (raw + 13400#64) dfsSp ⋆ R0) m ∧
      lkSfDfsPushLoopSpec S_sfind raw visLen fuel seenLen dfsSp 0#64 m Q

theorem lk_sf_dfs_push_deps_wp (Γ : Env) {S_sfind : Spec [i64, i64, i64] [i64]}
    (hSfM : SpecMono S_sfind) (hSfind : Γ.Has "lk_sf_seen_find" S_sfind) :
    ∀ xs m Q X, lkSfDfsPushDepsSpec S_sfind xs m Q X →
      Func.wp Γ lk_sf_dfs_push_deps.body xs m Q X := by
  dsimp [lk_sf_dfs_push_deps]; rintro ⟨raw, visLen, ⟨⟩⟩ m Q X ⟨sl0, ds0, R0, fuel0, hm0, hlp⟩
  unfold Func.wp lk_sf_dfs_push_deps_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64, i64, i64])
      (α := Nat × BitVec 64 × BitVec 64 × BitVec 64)
      (fun (_, sl, ds, k) => (sl, ds, k, ())) (fun (f, _, _, _) => f)
      (fun (f, sl, ds, k) ml => lkSfDfsPushLoopSpec S_sfind raw visLen f sl ds k ml Q)
      (fun _L hL => by
        dsimp only [wp, vals, Arg.val]
        exact hL (fuel0, sl0, ds0, 0#64) m hlp)
      fun _L (fuel, sl, ds, k) ml hcur ih => ?_
    dsimp only [Blocks.get] at hcur ⊢
    cases fuel with
    | zero =>
      rcases hcur with ⟨hult, oldS, oldD, Rw, hmw, hk⟩
      clear ih; sym => fsteps; ftactic => framecalc
    | succ fuel' =>
      dsimp only [lkSfDfsPushLoopSpec] at hcur
      by_cases hult : k.ult visLen = false
      · rw [ite_eq_left hult] at hcur
        rcases hcur with ⟨oldS, oldD, Rw, hmw, hk⟩
        clear ih; sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hult] at hcur
        have hultT : k.ult visLen = true := by
          cases h : k.ult visLen <;> simp [h] at hult ⊢
        rcases hcur with ⟨dep, Rd, hmd, hsf⟩
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hSfind hSfM hsf fun ⟨j, ⟨⟩⟩ m1 h1 => ?_
          dsimp only at h1 ⊢
          by_cases hj : j.ult sl = true
          · rw [ite_eq_left hj] at h1; rcases h1 with ⟨st, Rs, hms, hbr⟩
            by_cases hst1 : st = 1#64
            · rw [ite_eq_left hst1] at hbr; subst hst1; clear ih; sym => fsteps
            · rw [ite_eq_right hst1] at hbr
              by_cases hst0 : st = 0#64
              · rw [ite_eq_left hst0] at hbr; subst hst0
                by_cases hcap : (512#64 : BitVec 64).ule ds = true
                · rw [ite_eq_left hcap] at hbr; clear ih; sym => fsteps
                · rw [ite_eq_right hcap] at hbr
                  have hcapF : (512#64 : BitVec 64).ule ds = false := Bool.eq_false_iff.mpr hcap
                  rcases hbr with ⟨oldStk, Rk, hmk, hk2⟩
                  sym => fsteps; ftactic =>
                    rename_i m2 hm2
                    exact ih (fuel', sl, ds + 1#64, k + 1#64) m2 (Nat.lt_succ_self _)
                      (hk2 m2 (by framecalc using hm2))
              · rw [ite_eq_right hst0] at hbr
                have hnext := ih (fuel', sl, ds, k + 1#64) m1 (Nat.lt_succ_self _) hbr
                clear ih; sym => fsteps
          · rw [ite_eq_right hj] at h1
            have hjF : j.ult sl = false := Bool.eq_false_iff.mpr hj
            by_cases hcap : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
            · rw [ite_eq_left hcap] at h1; clear ih
              rcases hcap with hc1 | hc2
              · sym => fsteps
              · by_cases hc1 : (256#64 : BitVec 64).ule sl = true
                · sym => fsteps
                · have hc1F : (256#64 : BitVec 64).ule sl = false := Bool.eq_false_iff.mpr hc1
                  sym => fsteps
            · rw [ite_eq_right hcap] at h1
              have ⟨hc1n, hc2n⟩ := not_or.mp hcap
              have hc1F : (256#64 : BitVec 64).ule sl = false := Bool.eq_false_iff.mpr hc1n
              have hc2F : (512#64 : BitVec 64).ule ds = false := Bool.eq_false_iff.mpr hc2n
              rcases h1 with ⟨oldNm, oldSt, oldStk, Rn, hmn, hk2⟩
              sym => fsteps; ftactic =>
                rename_i m2 hm2
                exact ih (fuel', sl + 1#64, ds + 1#64, k + 1#64) m2 (Nat.lt_succ_self _)
                  (hk2 m2 (by framecalc using hm2))

/-! ## 5b. `lk_sf_dfs_scan_cinfo_wp` (Phase-2 Per-Decl Enqueue + Push + Scan + Dep-Push WP) -/

/-- Bundled callee specs for `lk_sf_dfs_scan_cinfo`. -/
structure LkSfDfsScanSpecs where
  S_enq : Spec [i64, i64, i64, i64] [i32]
  S_push : Spec [i64, i64, i64, i64] [i32]
  S_cget : Spec [i64, i32] [i64]
  S_scan : Spec [i64, i64, i64] [i64]
  S_pdeps : Spec [i64, i64] [i32]

/-- Bundled `SpecMono` + `Γ.Has` obligations for `lk_sf_dfs_scan_cinfo_wp`. -/
structure LkSfDfsScanEnvOk (Γ : Env) (S : LkSfDfsScanSpecs) : Prop where
  hEnM : SpecMono S.S_enq
  hPuM : SpecMono S.S_push
  hCgM : SpecMono S.S_cget
  hScM : SpecMono S.S_scan
  hPdM : SpecMono S.S_pdeps
  hEnq : Γ.Has "lk_ro_enqueue_cinfo_names" S.S_enq
  hPush : Γ.Has "lk_ro_push_cinfo_exprs" S.S_push
  hCget : Γ.Has "lk_ro_ctor_get" S.S_cget
  hScan : Γ.Has "lk_ro_scan_expr_stk" S.S_scan
  hPdeps : Γ.Has "lk_sf_dfs_push_deps" S.S_pdeps

@[expose] def lkSfDfsScanCinfoSpec (S : LkSfDfsScanSpecs) : Spec [i64, i64, i64] [i64] :=
  fun (raw, ci, steps, ()) m Q _ =>
    ∃ (oldVl : BitVec 64) (Rvl : Mem 64 → Prop),
      (cell64 (raw + 40#64) oldVl ⋆ Rvl) m ∧
      ∀ mC1, (cell64 (raw + 40#64) 0#64 ⋆ Rvl) mC1 →
        lkCps S.S_enq (ci, raw + 2128#64, 128#64, raw + 40#64, ()) (fun (eok, ()) mE =>
          if eok = 0#32 then Q (0xFFFFFFFFFFFFFFFF#64, ()) mE
          else ∃ (oldSp : BitVec 64) (Rsp : Mem 64 → Prop),
            (cell64 (raw + 16#64) oldSp ⋆ Rsp) mE ∧
            ∀ mE1, (cell64 (raw + 16#64) 0#64 ⋆ Rsp) mE1 →
              lkCps S.S_push (ci, raw + 80#64, 256#64, raw + 16#64, ()) (fun (pok, ()) mP =>
                if pok = 0#32 then Q (0xFFFFFFFFFFFFFFFF#64, ()) mP
                else lkCps S.S_cget (ci, 0#32, ()) (fun (v, ()) mV =>
                  lkCps S.S_cget (v, 0#32, ()) (fun (cval, ()) mCv =>
                    lkCps S.S_cget (cval, 1#32, ()) (fun (lps, ()) mLp =>
                      let dm :=
                        if lps = 1#64 then 0x00000F0000000000#64 else 0x0000070000000000#64
                      lkCps S.S_scan (raw, dm, steps, ()) (fun (steps2, ()) mSc =>
                        ∃ (esp2 : BitVec 64) (Re2 : Mem 64 → Prop),
                          (cell64 (raw + 16#64) esp2 ⋆ Re2) mSc ∧
                          if esp2 ≠ 0#64 then Q (0xFFFFFFFFFFFFFFFF#64, ()) mSc
                          else ∃ (vl2 : BitVec 64) (Rvl2 : Mem 64 → Prop),
                            (cell64 (raw + 40#64) vl2 ⋆ Rvl2) mSc ∧
                            lkCps S.S_pdeps (raw, vl2, ()) (fun (dok, ()) mD =>
                              if dok = 0#32 then Q (0xFFFFFFFFFFFFFFFF#64, ()) mD
                              else Q (steps2, ()) mD) mSc) mLp) mCv) mV) mP) mE1) mC1

theorem lk_sf_dfs_scan_cinfo_wp (Γ : Env) (S : LkSfDfsScanSpecs) (hE : LkSfDfsScanEnvOk Γ S) :
    ∀ xs m Q X, lkSfDfsScanCinfoSpec S xs m Q X →
      Func.wp Γ lk_sf_dfs_scan_cinfo.body xs m Q X := by
  dsimp [lk_sf_dfs_scan_cinfo]; rintro ⟨raw, ci, steps, ⟨⟩⟩ m Q X ⟨oldVl, Rvl, hmvl, hkC1⟩
  unfold Func.wp lk_sf_dfs_scan_cinfo_body
  sym => fsteps_nogrp; ftactic =>
  rename_i mC1 hmC1
  have hC1 := hkC1 mC1 (by framecalc using hmC1)
  refine wp_call_m hE.hEnq hE.hEnM hC1 fun ⟨eok, ⟨⟩⟩ mE hE2 => ?_
  dsimp only at hE2 ⊢
  by_cases heok : eok = 0#32
  · rw [ite_eq_left heok] at hE2; subst heok; sym => fsteps
  rw [ite_eq_right heok] at hE2; rcases hE2 with ⟨oldSp, Rsp, hmsp, hkE1⟩
  sym => fsteps_nogrp; ftactic =>
  rename_i mE1 hmE1
  have hE1 := hkE1 mE1 (by framecalc using hmE1)
  refine wp_call_m hE.hPush hE.hPuM hE1 fun ⟨pok, ⟨⟩⟩ mP hP => ?_
  dsimp only at hP ⊢
  by_cases hpok : pok = 0#32
  · rw [ite_eq_left hpok] at hP; subst hpok; sym => fsteps
  rw [ite_eq_right hpok] at hP; sym => fsteps_nogrp; ftactic =>
  refine wp_call_m hE.hCget hE.hCgM hP fun ⟨v, ⟨⟩⟩ mV hV => ?_
  sym => fsteps_nogrp; ftactic =>
  refine wp_call_m hE.hCget hE.hCgM hV fun ⟨cval, ⟨⟩⟩ mCv hCv => ?_
  dsimp only at hCv ⊢
  sym => fsteps_nogrp; ftactic =>
  rintro ⟨_Jdm, ⟨⟩⟩ ⟨hJdm, _⟩; dsimp only [Blocks.get] at hJdm
  have hAfterDm : ∀ dm mLp,
      lkCps S.S_scan (raw, dm, steps, ()) (fun (steps2, ()) mSc =>
        ∃ (esp2 : BitVec 64) (Re2 : Mem 64 → Prop),
          (cell64 (raw + 16#64) esp2 ⋆ Re2) mSc ∧
          if esp2 ≠ 0#64 then Q (0xFFFFFFFFFFFFFFFF#64, ()) mSc
          else ∃ (vl2 : BitVec 64) (Rvl2 : Mem 64 → Prop),
            (cell64 (raw + 40#64) vl2 ⋆ Rvl2) mSc ∧
            lkCps S.S_pdeps (raw, vl2, ()) (fun (dok, ()) mD =>
              if dok = 0#32 then Q (0xFFFFFFFFFFFFFFFF#64, ()) mD
              else Q (steps2, ()) mD) mSc) mLp → _Jdm (dm, ()) mLp := by
    intro dm mLp hDm; apply hJdm
    refine wp_call_m hE.hScan hE.hScM hDm fun ⟨steps2, ⟨⟩⟩ mSc ⟨esp2, Re2, hm2, hSc⟩ => ?_
    dsimp only at hSc ⊢
    by_cases he2 : esp2 ≠ 0#64
    · rw [ite_eq_left he2] at hSc; sym => fsteps
    rw [ite_eq_right he2] at hSc
    have he20 : esp2 = 0#64 := Classical.not_not.mp he2; subst he20
    rcases hSc with ⟨vl2, Rvl2, hmvl2, hPd⟩
    sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hE.hPdeps hE.hPdM hPd fun ⟨dok, ⟨⟩⟩ mD hD => ?_
    dsimp only at hD ⊢
    by_cases hdok : dok = 0#32
    · rw [ite_eq_left hdok] at hD; subst hdok; sym => fsteps
    rw [ite_eq_right hdok] at hD; sym => fsteps
  clear hJdm
  refine wp_call_m hE.hCget hE.hCgM hCv fun ⟨lps, ⟨⟩⟩ mLp hLp => ?_
  dsimp only at hLp ⊢
  by_cases hl1 : lps = 1#64
  · rw [ite_eq_left hl1] at hLp; subst hl1
    have hgo := hAfterDm 0x00000F0000000000#64 mLp hLp; clear hAfterDm; sym => fsteps
  · rw [ite_eq_right hl1] at hLp
    have hgo := hAfterDm 0x0000070000000000#64 mLp hLp; clear hAfterDm; sym => fsteps

/-! ## 6. FULL `lk_sf_check_expr_std3_wp` (Phase 1 + BOTH Phase-2 3-Color DFS Loops!) -/

/-- Spatial layout of `LkSfPgScratch` (`80` B). -/
@[expose] def lkSfPgScratchMem (p eStk eCap eSp vBuf vCap vLen mSteps wlP wlCap wlMax : BitVec 64) :
    Mem 64 → Prop :=
  cell64 p eStk ⋆ cell64 (p + 8#64) eCap ⋆ cell64 (p + 16#64) eSp ⋆
  cell64 (p + 24#64) vBuf ⋆ cell64 (p + 32#64) vCap ⋆ cell64 (p + 40#64) vLen ⋆
  cell64 (p + 48#64) mSteps ⋆ lkSfWorklistMem (p + 56#64) wlP wlCap wlMax

/-- Bundled callee specs for full Phase-1 + Phase-2 3-color DFS `lk_sf_check_expr_std3_wp`. -/
structure LkSfStd3Specs where
  S_isPtr : Spec [i64] [i32]
  S_isGnd : Spec [i64] [i32]
  S_cleanValid : Spec [i64] [i32]
  S_cget : Spec [i64, i32] [i64]
  S_isClean : Spec [i64, i64, i64] [i32]
  S_mal : Spec [i64, i64] [i64]
  S_free : Spec [i64, i64] []
  S_scan : Spec [i64, i64, i64] [i64]
  S_find : Spec [i64, i64, i64] [i64]
  S_safe : Spec [i64] [i32]
  S_cinm : Spec [i64] [i64]
  S_neq : Spec [i64, i64] [i32]
  S_tag : Spec [i64] [i32]
  S_canonAx : Spec [i64] [i32]
  S_quot : Spec [i64] [i32]
  S_scanCi : Spec [i64, i64, i64] [i64]

/-- Phase-2 Loop 1 (seed loop) CPS spec: copies initial `deps_buf[0..sc->vis_len-1]` into
`seen_names`, `seen_state` (0), and `dfs_stk`, failing closed on `seen_len >= 256 || dfs_sp >= 512`.
-/
@[expose] def lkSfSeedLoopSpec (raw : BitVec 64) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 →
    (Mem 64 → Prop) → (BitVec 64 → BitVec 64 → Mem 64 → Prop) → Prop
  | 0, sl, ds, k0, m, _, K_done =>
    ∃ (vl : BitVec 64) (Rv : Mem 64 → Prop),
      (cell64 (raw + 40#64) vl ⋆ Rv) m ∧ k0.ult vl = false ∧ K_done sl ds m
  | fuel + 1, sl, ds, k0, m, K_fail, K_done =>
    ∃ (vl : BitVec 64) (Rv : Mem 64 → Prop),
      (cell64 (raw + 40#64) vl ⋆ Rv) m ∧
      if k0.ult vl = false then K_done sl ds m
      else if (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true then
        K_fail m
      else ∃ (dep oldNm oldSt oldStk : BitVec 64) (Rd : Mem 64 → Prop),
        (cell64 (raw + 2128#64 + k0 * 8#64) dep ⋆
         cell64 (raw + 5200#64 + sl * 8#64) oldNm ⋆
         cell64 (raw + 7248#64 + sl * 8#64) oldSt ⋆
         cell64 (raw + 9296#64 + ds * 8#64) oldStk ⋆ Rd) m ∧
        ∀ m1,
          (cell64 (raw + 2128#64 + k0 * 8#64) dep ⋆
           cell64 (raw + 5200#64 + sl * 8#64) dep ⋆
           cell64 (raw + 7248#64 + sl * 8#64) 0#64 ⋆
           cell64 (raw + 9296#64 + ds * 8#64) sl ⋆ Rd) m1 →
          lkSfSeedLoopSpec raw fuel (sl + 1#64) (ds + 1#64) (k0 + 1#64) m1 K_fail K_done

/-- Post-3-color-mark body of one Phase-2 DFS node visit: stores `(seen_len, dfs_sp)`, calls
`lk_sf_dfs_scan_cinfo`, checks sentinel failure `0xFFFFFFFFFFFFFFFF`, and reloads counters. -/
@[expose] def lkSfDfsAfterColorSpec (D : LkSfStd3Specs) (raw steps1 sl ds2 ci : BitVec 64)
    (m : Mem 64) (K_fin : Post [i32])
    (K_next : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop :=
  ∃ (oldS oldD : BitVec 64) (Rpd : Mem 64 → Prop),
    (cell64 (raw + 13392#64) oldS ⋆ cell64 (raw + 13400#64) oldD ⋆ Rpd) m ∧
    ∀ mPd,
      (cell64 (raw + 13392#64) sl ⋆ cell64 (raw + 13400#64) ds2 ⋆ Rpd) mPd →
      lkCps D.S_scanCi (raw, ci, steps1, ()) (fun (steps2, ()) mD =>
        if steps2 = 0xFFFFFFFFFFFFFFFF#64 then K_fin (0#32, ()) mD
        else ∃ (sl' ds' : BitVec 64) (Rr : Mem 64 → Prop),
          (cell64 (raw + 13392#64) sl' ⋆ cell64 (raw + 13400#64) ds' ⋆ Rr) mD ∧
          K_next steps2 sl' ds' mD) mPd

/-- Post-tag-check body of one Phase-2 3-color DFS node visit (`DEFN`/`THM` gray-push vs. black
mark -> `lkSfDfsAfterColorSpec`). -/
@[expose] def lkSfDfsAfterTagSpec (D : LkSfStd3Specs) (raw : BitVec 64)
    (steps1 sl ds1 item ci : BitVec 64) (ciTag : BitVec 32) (m : Mem 64)
    (K_fin : Post [i32]) (K_next : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop :=
  if ciTag = 1#32 ∨ ciTag = 2#32 then
    if (512#64 : BitVec 64).ule ds1 = true then K_fin (0#32, ()) m
    else ∃ (oldSt oldStk : BitVec 64) (Rgr : Mem 64 → Prop),
      (cell64 (raw + 7248#64 + item * 8#64) oldSt ⋆
       cell64 (raw + 9296#64 + ds1 * 8#64) oldStk ⋆ Rgr) m ∧
      ∀ mC,
        (cell64 (raw + 7248#64 + item * 8#64) 1#64 ⋆
         cell64 (raw + 9296#64 + ds1 * 8#64) (item ||| 0x8000000000000000#64) ⋆ Rgr) mC →
        lkSfDfsAfterColorSpec D raw steps1 sl (ds1 + 1#64) ci mC K_fin K_next
  else ∃ (oldSt : BitVec 64) (Rbl : Mem 64 → Prop),
    (cell64 (raw + 7248#64 + item * 8#64) oldSt ⋆ Rbl) m ∧
    ∀ mC, (cell64 (raw + 7248#64 + item * 8#64) 2#64 ⋆ Rbl) mC →
      lkSfDfsAfterColorSpec D raw steps1 sl ds1 ci mC K_fin K_next

/-- Phase-2 Loop 2 (3-color iterative DFS) inductive CPS spec (`lk_sf_check_expr_std3`). -/
@[expose] def lkSfDfsLoopSpec (D : LkSfStd3Specs) (env raw : BitVec 64) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Post [i32] → Prop
  | 0, _, _, ds, m, K_fin => ds = 0#64 ∧ K_fin (1#32, ()) m
  | fuel + 1, steps, sl, ds, m, K_fin =>
    if ds = 0#64 then K_fin (1#32, ()) m
    else if (65536#64 : BitVec 64).ule steps = true then K_fin (0#32, ()) m
    else
      let steps1 := steps + 1#64
      let ds1 := ds - 1#64
      ∃ (item : BitVec 64) (Ri : Mem 64 → Prop),
        (cell64 (raw + 9296#64 + ds1 * 8#64) item ⋆ Ri) m ∧
        if (item &&& 0x8000000000000000#64) ≠ 0#64 then
          let cidx := item &&& 0x7FFFFFFFFFFFFFFF#64
          ∃ (oldSt : BitVec 64) (Rc : Mem 64 → Prop),
            (cell64 (raw + 7248#64 + cidx * 8#64) oldSt ⋆ Rc) m ∧
            ∀ m1, (cell64 (raw + 7248#64 + cidx * 8#64) 2#64 ⋆ Rc) m1 →
              lkSfDfsLoopSpec D env raw fuel steps1 sl ds1 m1 K_fin
        else ∃ (st : BitVec 64) (Rst : Mem 64 → Prop),
          (cell64 (raw + 7248#64 + item * 8#64) st ⋆ Rst) m ∧
          if st = 2#64 then lkSfDfsLoopSpec D env raw fuel steps1 sl ds1 m K_fin
          else if st = 1#64 then K_fin (0#32, ()) m
          else ∃ (nm : BitVec 64) (Rnm : Mem 64 → Prop),
            (cell64 (raw + 5200#64 + item * 8#64) nm ⋆ Rnm) m ∧
            lkCps D.S_isClean (0#64, env, nm, ()) (fun (icl, ()) mCl =>
              if icl ≠ 0#32 then
                ∃ (oldSt : BitVec 64) (Rcl : Mem 64 → Prop),
                  (cell64 (raw + 7248#64 + item * 8#64) oldSt ⋆ Rcl) mCl ∧
                  ∀ mCl2, (cell64 (raw + 7248#64 + item * 8#64) 2#64 ⋆ Rcl) mCl2 →
                    lkSfDfsLoopSpec D env raw fuel steps1 sl ds1 mCl2 K_fin
              else lkCps D.S_find (0#64, env, nm, ()) (fun (ci, ()) mF =>
                if ci = 0#64 then K_fin (0#32, ()) mF
                else lkCps D.S_safe (ci, ()) (fun (sf, ()) mS =>
                  if sf = 0#32 then K_fin (0#32, ()) mS
                  else lkCps D.S_cinm (ci, ()) (fun (cnm, ()) mCn =>
                    lkCps D.S_neq (cnm, nm, ()) (fun (neq, ()) mEq =>
                      if neq = 0#32 then K_fin (0#32, ()) mEq
                      else lkCps D.S_tag (ci, ()) (fun (ciTag, ()) mT =>
                        let kAfterTag (mTag : Mem 64) : Prop :=
                          lkSfDfsAfterTagSpec D raw steps1 sl ds1 item ci ciTag mTag K_fin
                            (fun stp' sl' ds' mN =>
                              lkSfDfsLoopSpec D env raw fuel stp' sl' ds' mN K_fin)
                        if ciTag = 0#32 then
                          lkCps D.S_canonAx (ci, ()) (fun (axOk, ()) mA =>
                            if axOk = 0#32 then K_fin (0#32, ()) mA else kAfterTag mA) mT
                        else if ciTag = 4#32 then
                          lkCps D.S_quot (nm, ()) (fun (qOk, ()) mQ =>
                            if qOk = 0#32 then K_fin (0#32, ()) mQ else kAfterTag mQ) mT
                        else
                          lkCps D.S_quot (nm, ()) (fun (isQ, ()) mQ =>
                            if isQ ≠ 0#32 then K_fin (0#32, ()) mQ else kAfterTag mQ) mT)
                      mEq) mCn) mS) mF) mCl) m

/-- Full Phase-1 + Phase-2 3-color DFS CPS contract for `lk_sf_check_expr_std3(rt, env, proof_o)`:
includes O(1) top-level const shortcut + per-node clean-bit leaf pruning, plus full Phase-1/2
3-color DFS, canonical `std3` axiom check, `Quot` anti-shadowing, gray-node cycle detection, and
`c0_mheap_free` on every exit! -/
@[expose] def lkSfCheckExprStd3Spec (D : LkSfStd3Specs) : Spec [i64, i64, i64] [i32] :=
  fun (rt, env, proofO, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 then Q (0#32, ()) m
    else ∃ (upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ R0) m ∧
      if upEnv ≠ 0#64 then Q (0#32, ()) m
      else lkCps D.S_isPtr (proofO, ()) (fun (ip, ()) m1 =>
        if ip = 0#32 then Q (0#32, ()) m1
        else lkCps D.S_isGnd (proofO, ()) (fun (ig, ()) m2 =>
          if ig = 0#32 then Q (0#32, ()) m2
          else
            let kSlow (mS : Mem 64) : Prop :=
              lkCps D.S_mal (rt, 13408#64, ()) (fun (raw, ()) m3 =>
                if raw = 0#64 then Q (0#32, ()) m3
                else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
                  (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆
                   cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
                  ∀ m4,
                    (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
                      65536#64 (raw + 3152#64) 128#64 65536#64 ⋆
                     cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
                    lkCps D.S_scan (raw, 0x00000F0000000000#64, 0#64, ()) (fun (steps0, ()) m5 =>
                      ∃ (esp : BitVec 64) (R5 : Mem 64 → Prop),
                        (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
                        let kFreeFail (mF : Mem 64) : Prop :=
                          lkCps D.S_free (rt, raw, ()) (fun () m6 => Q (0#32, ()) m6) mF
                        let kFin : Post [i32] := fun (ok, ()) mF =>
                          lkCps D.S_free (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF
                        if esp ≠ 0#64 then kFreeFail m5
                        else ∃ (seedFuel : Nat),
                          lkSfSeedLoopSpec raw seedFuel 0#64 0#64 0#64 m5 kFreeFail
                            (fun sl0 ds0 m6 =>
                              ∃ (dfsFuel : Nat),
                                lkSfDfsLoopSpec D env raw dfsFuel steps0 sl0 ds0 m6 kFin)) m4) mS
            lkCps D.S_cleanValid (env, ()) (fun (cv, ()) m2a =>
              if cv = 0#32 then kSlow m2a
              else lkCps D.S_tag (proofO, ()) (fun (ptg, ()) m2b =>
                if ptg ≠ 4#32 then kSlow m2b
                else lkCps D.S_cget (proofO, 1#32, ()) (fun (pus, ()) m2c =>
                  if pus ≠ 1#64 then kSlow m2c
                  else lkCps D.S_cget (proofO, 0#32, ()) (fun (pnm, ()) m2d =>
                    lkCps D.S_isClean (0#64, env, pnm, ()) (fun (icl, ()) m2e =>
                      if icl ≠ 0#32 then Q (1#32, ()) m2e
                      else kSlow m2e) m2d) m2c) m2b) m2a) m2) m1) m

/-- Bundled `SpecMono` + `Γ.Has` obligations for `lk_sf_check_expr_std3_wp`. -/
structure LkSfStd3EnvOk (Γ : Env) (D : LkSfStd3Specs) : Prop where
  hIpM : SpecMono D.S_isPtr
  hIgM : SpecMono D.S_isGnd
  hCvM : SpecMono D.S_cleanValid
  hCgM : SpecMono D.S_cget
  hClM : SpecMono D.S_isClean
  hMaM : SpecMono D.S_mal
  hFrM : SpecMono D.S_free
  hScM : SpecMono D.S_scan
  hFiM : SpecMono D.S_find
  hSfM : SpecMono D.S_safe
  hCnM : SpecMono D.S_cinm
  hEqM : SpecMono D.S_neq
  hTgM : SpecMono D.S_tag
  hAxM : SpecMono D.S_canonAx
  hQuM : SpecMono D.S_quot
  hCiM : SpecMono D.S_scanCi
  hIsPtr : Γ.Has "lk_ro_is_ptr" D.S_isPtr
  hIsGnd : Γ.Has "lk_ro_expr_is_ground" D.S_isGnd
  hCleanValid : Γ.Has "lk_env_clean_valid" D.S_cleanValid
  hCget : Γ.Has "lk_ro_ctor_get" D.S_cget
  hIsClean : Γ.Has "lk_env_is_entry_clean" D.S_isClean
  hMal : Γ.Has "c0_mheap_malloc" D.S_mal
  hFree : Γ.Has "c0_mheap_free" D.S_free
  hScan : Γ.Has "lk_ro_scan_expr_stk" D.S_scan
  hFind : Γ.Has "lk_sf_env_find_local" D.S_find
  hSafe : Γ.Has "lk_ro_cinfo_is_safe_decl" D.S_safe
  hCinm : Γ.Has "lk_cinfo_name" D.S_cinm
  hNeq : Γ.Has "lk_ro_name_eq" D.S_neq
  hTag : Γ.Has "lk_ro_obj_tag" D.S_tag
  hCanonAx : Γ.Has "lk_sf_check_canon_std3_axiom" D.S_canonAx
  hQuot : Γ.Has "lk_ro_name_is_std_quot" D.S_quot
  hScanCi : Γ.Has "lk_sf_dfs_scan_cinfo" D.S_scanCi

private theorem lkSfSeedLoopSpec_cases {raw sl ds k0 : BitVec 64} {sfuel : Nat} {ml : Mem 64}
    {K_fail : Mem 64 → Prop} {K_done : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (h : lkSfSeedLoopSpec raw sfuel sl ds k0 ml K_fail K_done) :
    ∃ (vl : BitVec 64) (Rv : Mem 64 → Prop),
      (cell64 (raw + 40#64) vl ⋆ Rv) ml ∧
      ((k0.ult vl = true ∧ ∃ sf', sf' < sfuel ∧
         if (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true then K_fail ml
         else ∃ (dep oldNm oldSt oldStk : BitVec 64) (Rd : Mem 64 → Prop),
           (cell64 (raw + 2128#64 + k0 * 8#64) dep ⋆
            cell64 (raw + 5200#64 + sl * 8#64) oldNm ⋆
            cell64 (raw + 7248#64 + sl * 8#64) oldSt ⋆
            cell64 (raw + 9296#64 + ds * 8#64) oldStk ⋆ Rd) ml ∧
           ∀ m1,
             (cell64 (raw + 2128#64 + k0 * 8#64) dep ⋆
              cell64 (raw + 5200#64 + sl * 8#64) dep ⋆
              cell64 (raw + 7248#64 + sl * 8#64) 0#64 ⋆
              cell64 (raw + 9296#64 + ds * 8#64) sl ⋆ Rd) m1 →
             lkSfSeedLoopSpec raw sf' (sl + 1#64) (ds + 1#64) (k0 + 1#64) m1 K_fail K_done) ∨
       (k0.ult vl = false ∧ K_done sl ds ml)) := by
  cases sfuel with
  | zero =>
    rcases h with ⟨vl, Rv, hmv, hult, hdone⟩; exact ⟨vl, Rv, hmv, Or.inr ⟨hult, hdone⟩⟩
  | succ sf' =>
    rcases h with ⟨vl, Rv, hmv, hbr⟩
    by_cases hult : k0.ult vl = false
    · rw [ite_eq_left hult] at hbr; exact ⟨vl, Rv, hmv, Or.inr ⟨hult, hbr⟩⟩
    · rw [ite_eq_right hult] at hbr
      have hultT : k0.ult vl = true := by cases hx : k0.ult vl <;> simp [hx] at hult ⊢
      exact ⟨vl, Rv, hmv, Or.inl ⟨hultT, sf', Nat.lt_succ_self _, hbr⟩⟩

theorem lk_sf_check_expr_std3_wp (Γ : Env) (D : LkSfStd3Specs) (hE : LkSfStd3EnvOk Γ D) :
    ∀ xs m Q X, lkSfCheckExprStd3Spec D xs m Q X →
      Func.wp Γ lk_sf_check_expr_std3.body xs m Q X := by
  dsimp [lk_sf_check_expr_std3]; rintro ⟨rt, env, proofO, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_check_expr_std3_body; dsimp only [lkSfCheckExprStd3Spec] at h
  by_cases h0 : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h; have ⟨hrt0, hen0⟩ := not_or.mp h0
  rcases h with ⟨upEnv, R0, hm0, hbr⟩
  by_cases hup : upEnv ≠ 0#64
  · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hup; subst hup0
  sym => fsteps; ftactic =>
  refine wp_call_m hE.hIsPtr hE.hIpM hbr fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_
  clear hbr; dsimp only at h1 ⊢
  by_cases hip : ip = 0#32
  · rw [ite_eq_left hip] at h1; subst hip; sym => fsteps
  rw [ite_eq_right hip] at h1; sym => fsteps; ftactic =>
  refine wp_call_m hE.hIsGnd hE.hIgM h1 fun ⟨ig, ⟨⟩⟩ m2 h2 => ?_
  clear h1; dsimp only at h2 ⊢
  by_cases hig : ig = 0#32
  · rw [ite_eq_left hig] at h2; subst hig; sym => fsteps
  rw [ite_eq_right hig] at h2; sym => fsteps_nogrp; ftactic =>
  rintro ⟨_Jfp, ⟨⟩⟩ ⟨hJfp, _⟩; dsimp only [Blocks.get] at hJfp
  have hSlow : ∀ mS,
      lkCps D.S_mal (rt, 13408#64, ()) (fun (raw, ()) m3 =>
        if raw = 0#64 then Q (0#32, ()) m3
        else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
          (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆
           cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
          ∀ m4,
            (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
              65536#64 (raw + 3152#64) 128#64 65536#64 ⋆
             cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
            lkCps D.S_scan (raw, 0x00000F0000000000#64, 0#64, ()) (fun (steps0, ()) m5 =>
              ∃ (esp : BitVec 64) (R5 : Mem 64 → Prop),
                (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
                let kFreeFail (mF : Mem 64) : Prop :=
                  lkCps D.S_free (rt, raw, ()) (fun () m6 => Q (0#32, ()) m6) mF
                let kFin : Post [i32] := fun (ok, ()) mF =>
                  lkCps D.S_free (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF
                if esp ≠ 0#64 then kFreeFail m5
                else ∃ (seedFuel : Nat),
                  lkSfSeedLoopSpec raw seedFuel 0#64 0#64 0#64 m5 kFreeFail
                    (fun sl0 ds0 m6 =>
                      ∃ (dfsFuel : Nat),
                        lkSfDfsLoopSpec D env raw dfsFuel steps0 sl0 ds0 m6 kFin)) m4) mS →
      _Jfp () mS := by
    intro mS hS; apply hJfp; clear hJfp h2 h0 hrt0 hen0 hm0 hup hip hig
    sym => fsteps; ftactic =>
    refine wp_call_m hE.hMal hE.hMaM hS fun ⟨raw, ⟨⟩⟩ m3 h3 => ?_
    clear hS; dsimp only at h3 ⊢
    by_cases hrw : raw = 0#64
    · rw [ite_eq_left hrw] at h3; subst hrw; sym => fsteps
    rw [ite_eq_right hrw] at h3
    rcases h3 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hms, hk4⟩
    unfold lkSfPgScratchMem lkSfWorklistMem at hms
    sym => fsteps; ftactic =>
    rename_i m4 hm4
    have h4 := hk4 m4 (by unfold lkSfPgScratchMem lkSfWorklistMem; framecalc using hm4)
    clear hms hk4
    refine wp_call_m hE.hScan hE.hScM h4 fun ⟨steps0, ⟨⟩⟩ m5 ⟨esp, R5, hm5, h5⟩ => ?_
    clear h4; dsimp only at h5 ⊢
    by_cases hesp : esp ≠ 0#64
    · rw [ite_eq_left hesp] at h5; sym => fsteps; ftactic =>
        exact wp_call_m hE.hFree hE.hFrM h5 fun () _ hq => by sym => fsteps
    rw [ite_eq_right hesp] at h5
    have hesp0 : esp = 0#64 := Classical.not_not.mp hesp; subst hesp0
    rcases h5 with ⟨seedFuel0, hseed0⟩
    clear hrw hesp hm4
    let kFreeFail : Mem 64 → Prop := fun mF =>
      lkCps D.S_free (rt, raw, ()) (fun () m6 => Q (0#32, ()) m6) mF
    let kFin : Post [i32] := fun (ok, ()) mF =>
      lkCps D.S_free (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF
    sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64, i64, i64])
      (α := Nat × BitVec 64 × BitVec 64 × BitVec 64)
      (fun (_, sl, ds, k0) => (sl, ds, k0, ())) (fun (f, _, _, _) => f)
      (fun (f, sl, ds, k0) ml =>
        lkSfSeedLoopSpec raw f sl ds k0 ml kFreeFail
          (fun slE dsE mE => ∃ dfsFuel, lkSfDfsLoopSpec D env raw dfsFuel steps0 slE dsE mE kFin))
      (fun _L1 hL1 => by
        dsimp only [wp, vals, Arg.val]; exact hL1 (seedFuel0, 0#64, 0#64, 0#64) m5 hseed0)
      fun _L1 (sfuel, sl, ds, k0) ml hcur ih1 => ?_
    clear hseed0; dsimp only [Blocks.get] at hcur ⊢
    rcases lkSfSeedLoopSpec_cases hcur with ⟨vl, Rv, hmv, hStep1 | ⟨hult, dfsFuel0, hdfs0⟩⟩
    · rcases hStep1 with ⟨hultT, sf', hlt, hbr1⟩
      clear hcur
      by_cases hcap : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
      · rw [ite_eq_left hcap] at hbr1; clear ih1
        rcases hcap with hc1 | hc2
        · sym => fsteps; ftactic =>
            exact wp_call_m hE.hFree hE.hFrM hbr1 fun () _ hq => by sym => fsteps
        · by_cases hc1 : (256#64 : BitVec 64).ule sl = true
          · sym => fsteps; ftactic =>
              exact wp_call_m hE.hFree hE.hFrM hbr1 fun () _ hq => by sym => fsteps
          · have hc1F : (256#64 : BitVec 64).ule sl = false := Bool.eq_false_iff.mpr hc1
            sym => fsteps; ftactic =>
              exact wp_call_m hE.hFree hE.hFrM hbr1 fun () _ hq => by sym => fsteps
      rw [ite_eq_right hcap] at hbr1
      have ⟨hc1n, hc2n⟩ := not_or.mp hcap
      have hc1F : (256#64 : BitVec 64).ule sl = false := Bool.eq_false_iff.mpr hc1n
      have hc2F : (512#64 : BitVec 64).ule ds = false := Bool.eq_false_iff.mpr hc2n
      rcases hbr1 with ⟨dep, oldNm, oldSt, oldStk, Rd, hmd, hk1⟩
      sym => fsteps; ftactic =>
      rename_i m1 hm1
      exact ih1 (sf', sl + 1#64, ds + 1#64, k0 + 1#64) m1 hlt (hk1 m1 (by framecalc using hm1))
    clear ih1 hcur
    sym => fsteps_nogrp; ftactic =>
    rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
    have hExitDfs : ∀ (s1 s2 s3 : BitVec 64) (ok : BitVec 32) (mF : Mem 64),
        kFin (ok, ()) mF → _J2 (s1, s2, s3, ok, ()) mF := by
      intro s1 s2 s3 ok mF hkf; apply hJ2; sym => fsteps; ftactic =>
        exact wp_call_m hE.hFree hE.hFrM hkf fun () _ hq => by sym => fsteps
    clear hJ2
    sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64, i64, i64])
      (α := Nat × BitVec 64 × BitVec 64 × BitVec 64)
      (fun (_, stp, s, d) => (stp, s, d, ())) (fun (f, _, _, _) => f)
      (fun (f, stp, s, d) mD => lkSfDfsLoopSpec D env raw f stp s d mD kFin)
      (fun _L2 hL2 => by
        dsimp only [wp, vals, Arg.val]; exact hL2 (dfsFuel0, steps0, sl, ds) ml hdfs0)
      fun _L2 (dfuel, stp, sl2, ds2) mD hcur2 ih2 => ?_
    clear hdfs0 hmv Rv hult hm5 R5; dsimp only [Blocks.get] at hcur2 ⊢
    by_cases hds0 : ds2 = 0#64
    · have hfin : kFin (1#32, ()) mD := by
        cases dfuel with
        | zero => exact hcur2.2
        | succ _ =>
          dsimp only [lkSfDfsLoopSpec] at hcur2; rw [ite_eq_left hds0] at hcur2; exact hcur2
      subst hds0; clear ih2 hcur2
      have hdone := hExitDfs stp sl2 0#64 1#32 mD hfin; clear hExitDfs; sym => fsteps
    have hult0 : (0#64 : BitVec 64).ult ds2 = true := by
      simp [BitVec.ult]; exact Nat.pos_of_ne_zero fun hz => hds0 (BitVec.eq_of_toNat_eq hz)
    cases dfuel with
    | zero => exact absurd hcur2.1 hds0
    | succ df' =>
    dsimp only [lkSfDfsLoopSpec] at hcur2; rw [ite_eq_right hds0] at hcur2
    by_cases hstLim : (65536#64 : BitVec 64).ule stp = true
    · rw [ite_eq_left hstLim] at hcur2; clear ih2
      have hdone := hExitDfs stp sl2 ds2 0#32 mD hcur2; clear hExitDfs; sym => fsteps
    rw [ite_eq_right hstLim] at hcur2
    have hstLimF : (65536#64 : BitVec 64).ule stp = false := Bool.eq_false_iff.mpr hstLim
    rcases hcur2 with ⟨item, Ri, hmi, hbr2⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [ite_eq_left (show (item &&& 0x8000000000000000#64) ≠ 0#64 by simpa using hc)] at hbr2
          rcases hbr2 with ⟨oldSt, Rc, hmc, hk1⟩
          clear hmi Ri hExitDfs
        fsteps
        ftactic =>
          rename_i mN hmN
          exact ih2 (df', stp + 1#64, sl2, ds2 - 1#64) mN (Nat.lt_succ_self _)
            (hk1 mN (by framecalc using hmN))
      · ftactic =>
          rw [ite_eq_right (show ¬ (item &&& 0x8000000000000000#64) ≠ 0#64 by simpa using hc)]
            at hbr2
          rcases hbr2 with ⟨st, Rst, hmst, hbrSt⟩
          clear hmi Ri
        fsteps_nogrp
        · ftactic =>
            rw [ite_eq_left (show st = 2#64 by simpa using hc)] at hbrSt
            exact ih2 (df', stp + 1#64, sl2, ds2 - 1#64) mD (Nat.lt_succ_self _) hbrSt
        · ftactic =>
            have h1 : st = 1#64 := by simpa using hc
            rw [ite_eq_right (show st ≠ 2#64 by rw [h1]; decide), ite_eq_left h1] at hbrSt
            exact hbrSt
        · ftactic =>
            rename_i hst2
            rw [ite_eq_right (show st ≠ 2#64 by simpa using hst2),
              ite_eq_right (show st ≠ 1#64 by simpa using hc)] at hbrSt
            clear hmst Rst
            rcases hbrSt with ⟨nm, Rnm, hmnm, hclean⟩
          fsteps_nogrp
          ftactic =>
            clear hmnm Rnm
            refine wp_call_m hE.hIsClean hE.hClM hclean fun ⟨icl, ⟨⟩⟩ mCl hCl => ?_
            clear hclean; dsimp only at hCl ⊢
            by_cases hicl : icl ≠ 0#32
          · ftactic =>
              rw [ite_eq_left hicl] at hCl
              rcases hCl with ⟨oldSt, Rcl, hmcl, hkCl⟩
              clear hExitDfs
            fsteps
            ftactic =>
              rename_i mCl2 hmCl2
              exact ih2 (df', stp + 1#64, sl2, ds2 - 1#64) mCl2 (Nat.lt_succ_self _)
                (hkCl mCl2 (by framecalc using hmCl2))
          · ftactic =>
              rw [ite_eq_right hicl] at hCl
              have hicl0 : icl = 0#32 := Classical.not_not.mp hicl; subst hicl0
            fsteps_nogrp
            ftactic =>
              refine wp_call_m hE.hFind hE.hFiM hCl fun ⟨ci, ⟨⟩⟩ mF hF => ?_
              clear hCl; dsimp only at hF ⊢
              by_cases hci0 : ci = 0#64
            · ftactic =>
                rw [ite_eq_left hci0] at hF; subst hci0; clear ih2
                have hdone := hExitDfs (stp + 1#64) sl2 (ds2 - 1#64) 0#32 mF hF
                clear hExitDfs
              fsteps
            · ftactic =>
                rw [ite_eq_right hci0] at hF
              fsteps_nogrp
              ftactic =>
                refine wp_call_m hE.hSafe hE.hSfM hF fun ⟨sf, ⟨⟩⟩ mS hS => ?_
                clear hF; dsimp only at hS ⊢
                by_cases hsf0 : sf = 0#32
              · ftactic =>
                  rw [ite_eq_left hsf0] at hS; subst hsf0; clear ih2
                  have hdone := hExitDfs (stp + 1#64) sl2 (ds2 - 1#64) 0#32 mS hS
                  clear hExitDfs
                fsteps
              · ftactic =>
                  rw [ite_eq_right hsf0] at hS
                fsteps_nogrp
                ftactic =>
                  refine wp_call_m hE.hCinm hE.hCnM hS fun ⟨cnm, ⟨⟩⟩ mCn hCn => ?_
                  clear hS
                fsteps_nogrp
                ftactic =>
                  refine wp_call_m hE.hNeq hE.hEqM hCn fun ⟨neq, ⟨⟩⟩ mEq hEq => ?_
                  clear hCn; dsimp only at hEq ⊢
                  by_cases hneq0 : neq = 0#32
                · ftactic =>
                    rw [ite_eq_left hneq0] at hEq; subst hneq0; clear ih2
                    have hdone := hExitDfs (stp + 1#64) sl2 (ds2 - 1#64) 0#32 mEq hEq
                    clear hExitDfs
                  fsteps
                · ftactic =>
                    rw [ite_eq_right hneq0] at hEq
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_m hE.hTag hE.hTgM hEq fun ⟨ciTag, ⟨⟩⟩ mT hT => ?_
                    clear hEq; dsimp only at hT ⊢
                    let kNxt := fun stp' sl' ds' mN =>
                      lkSfDfsLoopSpec D env raw df' stp' sl' ds' mN kFin
                    rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩; dsimp only [Blocks.get] at hJtag
                    have hAfterTag : ∀ mTag,
                        lkSfDfsAfterTagSpec D raw (stp + 1#64) sl2 (ds2 - 1#64) item ci ciTag mTag
                          kFin kNxt → _Jtag (1#32, ()) mTag := by
                      clear hT
                      intro mTag hAT; apply hJtag
                      dsimp only [lkSfDfsAfterTagSpec] at hAT
                      rintro ⟨_Jcol, ⟨⟩⟩ ⟨hJcol, _⟩; dsimp only [Blocks.get] at hJcol
                      have hAfterCol : ∀ dsC mC,
                          lkSfDfsAfterColorSpec D raw (stp + 1#64) sl2 dsC ci mC kFin kNxt →
                          _Jcol (dsC, 1#32, ()) mC := by
                        clear hAT hJtag
                        intro dsC mC ⟨oldS, oldD, Rpd, hmpd, hkPd⟩; apply hJcol
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i mPd hmPd
                            have hPd := hkPd mPd (by framecalc using hmPd)
                            clear hmpd hkPd
                            refine wp_call_m hE.hScanCi hE.hCiM hPd fun ⟨steps2, ⟨⟩⟩ mD2 hD2 => ?_
                            clear hPd; dsimp only at hD2 ⊢
                            by_cases hbad : steps2 = 0xFFFFFFFFFFFFFFFF#64
                          · ftactic =>
                              rw [ite_eq_left hbad] at hD2; subst hbad; clear ih2
                              have hdone := hExitDfs 0xFFFFFFFFFFFFFFFF#64 sl2 dsC 0#32 mD2 hD2
                              clear hExitDfs
                            fsteps
                          · ftactic =>
                              rw [ite_eq_right hbad] at hD2
                              rcases hD2 with ⟨sl', ds', Rr, hmr, hNxt⟩
                              have hgo := ih2 (df', steps2, sl', ds') mD2 (Nat.lt_succ_self _) hNxt
                              clear ih2 hExitDfs
                            fsteps
                      clear hJcol
                      rintro ⟨_Jgr, ⟨⟩⟩ ⟨hJgr, _⟩; dsimp only [Blocks.get] at hJgr
                      by_cases hdt : ciTag = 1#32 ∨ ciTag = 2#32
                      · rw [ite_eq_left hdt] at hAT
                        have hGr : _Jgr () mTag := by
                          apply hJgr
                          by_cases hcap : (512#64 : BitVec 64).ule (ds2 - 1#64) = true
                          · rw [ite_eq_left hcap] at hAT; clear ih2
                            have hdone := hExitDfs (stp + 1#64) sl2 (ds2 - 1#64) 0#32 mTag hAT
                            clear hExitDfs hAfterCol; sym => fsteps
                          rw [ite_eq_right hcap] at hAT
                          have hcapF : (512#64 : BitVec 64).ule (ds2 - 1#64) = false :=
                            Bool.eq_false_iff.mpr hcap
                          rcases hAT with ⟨oldSt, oldStk, Rgr, hmgr, hkC⟩
                          sym =>
                            fsteps
                            ftactic =>
                              rename_i mC hmC
                              exact hkC mC (by framecalc using hmC)
                        clear hJgr hAfterCol hExitDfs hAT
                        rcases hdt with rfl | rfl <;> sym => fsteps
                      rw [ite_eq_right hdt] at hAT
                      have ⟨hnt1, hnt2⟩ := not_or.mp hdt; clear hJgr hExitDfs
                      rcases hAT with ⟨oldSt, Rbl, hmbl, hkC⟩
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i mC hmC
                          exact hkC mC (by framecalc using hmC)
                    clear hJtag
                    by_cases hax : ciTag = 0#32
                  · ftactic =>
                      rw [ite_eq_left hax] at hT; subst hax
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_m hE.hCanonAx hE.hAxM hT fun ⟨axOk, ⟨⟩⟩ mA hA => ?_
                      clear hT; dsimp only at hA ⊢
                      by_cases ha0 : axOk = 0#32
                    · ftactic =>
                        rw [ite_eq_left ha0] at hA; subst ha0; clear ih2 hAfterTag
                        have hdone := hExitDfs (stp + 1#64) sl2 (ds2 - 1#64) 0#32 mA hA
                        clear hExitDfs
                      fsteps
                    · ftactic =>
                        rw [ite_eq_right ha0] at hA
                        have hgo := hAfterTag mA hA; clear hAfterTag hExitDfs
                      fsteps
                  · ftactic =>
                      rw [ite_eq_right hax] at hT
                    fsteps_nogrp
                    ftactic =>
                      rintro ⟨_Jtag2, ⟨⟩⟩ ⟨hJtag2, _⟩; dsimp only [Blocks.get] at hJtag2
                      have hAfterTag2 : ∀ mTag,
                          lkSfDfsAfterTagSpec D raw (stp + 1#64) sl2 (ds2 - 1#64) item ci ciTag mTag
                            kFin kNxt → _Jtag2 (1#32, ()) mTag := by
                        intro mTag hAT; apply hJtag2; exact hAfterTag mTag hAT
                      clear hJtag2 hAfterTag
                      by_cases hqt : ciTag = 4#32
                    · ftactic =>
                        rw [ite_eq_left hqt] at hT; subst hqt
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_m hE.hQuot hE.hQuM hT fun ⟨qOk, ⟨⟩⟩ mQ hQ => ?_
                        clear hT; dsimp only at hQ ⊢
                        by_cases hq0 : qOk = 0#32
                      · ftactic =>
                          rw [ite_eq_left hq0] at hQ; subst hq0; clear ih2 hAfterTag2
                          have hdone := hExitDfs (stp + 1#64) sl2 (ds2 - 1#64) 0#32 mQ hQ
                          clear hExitDfs
                        fsteps
                      · ftactic =>
                          rw [ite_eq_right hq0] at hQ
                          have hgo := hAfterTag2 mQ hQ; clear hAfterTag2 hExitDfs
                        fsteps
                    · ftactic =>
                        rw [ite_eq_right hqt] at hT
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_m hE.hQuot hE.hQuM hT fun ⟨isQ, ⟨⟩⟩ mQ hQ => ?_
                        clear hT; dsimp only at hQ ⊢
                        by_cases hq0 : isQ ≠ 0#32
                      · ftactic =>
                          rw [ite_eq_left hq0] at hQ; clear ih2 hAfterTag2
                          have hdone := hExitDfs (stp + 1#64) sl2 (ds2 - 1#64) 0#32 mQ hQ
                          clear hExitDfs
                        fsteps
                      · ftactic =>
                          rw [ite_eq_right hq0] at hQ
                          have hq00 : isQ = 0#32 := Classical.not_not.mp hq0; subst hq00
                          have hgo := hAfterTag2 mQ hQ; clear hAfterTag2 hExitDfs
                        fsteps
  clear hJfp
  refine wp_call_m hE.hCleanValid hE.hCvM h2 fun ⟨cv, ⟨⟩⟩ m2a h2a => ?_
  clear h2; dsimp only at h2a ⊢
  by_cases hcv : cv = 0#32
  · rw [ite_eq_left hcv] at h2a; subst hcv
    have hgo := hSlow m2a h2a; clear hSlow; sym => fsteps
  rw [ite_eq_right hcv] at h2a; sym => fsteps; ftactic =>
  refine wp_call_m hE.hTag hE.hTgM h2a fun ⟨ptg, ⟨⟩⟩ m2b h2b => ?_
  clear h2a; dsimp only at h2b ⊢
  by_cases hptg : ptg ≠ 4#32
  · rw [ite_eq_left hptg] at h2b
    have hgo := hSlow m2b h2b; clear hSlow; sym => fsteps
  rw [ite_eq_right hptg] at h2b; have hptg4 : ptg = 4#32 := Classical.not_not.mp hptg; subst hptg4
  sym => fsteps; ftactic =>
  refine wp_call_m hE.hCget hE.hCgM h2b fun ⟨pus, ⟨⟩⟩ m2c h2c => ?_
  clear h2b; dsimp only at h2c ⊢
  by_cases hpus : pus ≠ 1#64
  · rw [ite_eq_left hpus] at h2c
    have hgo := hSlow m2c h2c; clear hSlow; sym => fsteps
  rw [ite_eq_right hpus] at h2c; have hpus1 : pus = 1#64 := Classical.not_not.mp hpus; subst hpus1
  sym => fsteps; ftactic =>
  refine wp_call_m hE.hCget hE.hCgM h2c fun ⟨pnm, ⟨⟩⟩ m2d h2d => ?_
  clear h2c; sym => fsteps; ftactic =>
  refine wp_call_m hE.hIsClean hE.hClM h2d fun ⟨icl, ⟨⟩⟩ m2e h2e => ?_
  clear h2d; dsimp only at h2e ⊢
  by_cases hicl : icl ≠ 0#32
  · rw [ite_eq_left hicl] at h2e; clear hSlow; sym => fsteps
  rw [ite_eq_right hicl] at h2e; have hicl0 : icl = 0#32 := Classical.not_not.mp hicl; subst hicl0
  have hgo := hSlow m2e h2e; clear hSlow; sym => fsteps

end

private theorem lkSfWpDecode_std3_bundle : True := by
  let _ := @lk_sf_seen_find_wp
  let _ := @lk_sf_verify_env_pinned_wp
  let _ := @lk_sf_cur_u8_wp
  let _ := @lk_sf_cur_u32_wp
  let _ := @lk_sf_cur_u64_wp
  let _ := @lk_sf_check_canon_std3_axiom_wp
  let _ := @lk_sf_dfs_push_deps_wp
  let _ := @lk_sf_dfs_scan_cinfo_wp
  let _ := @lk_sf_check_expr_std3_wp
  trivial

#assert_std3 lkSfWpDecode_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
