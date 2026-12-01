/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_tiers_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_tiers_ensure_init
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_sync_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_compute_tier_limits_mode
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_compute_and_set_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_decision_rate_init
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Framing, `M6HdrExt` Lemmas & Callee Abstractions for `Proofs.Tiers`

Provides shared `M6HdrExt` initialization/preservation facts, `fullHdr_eq_switched_sep`,
pure join helper `wp_pure_group`, and frame/update-parameterized callee interfaces
(`InitCall`, `EnsureCall`, `SyncCall`, `ComputeModeCall`, `ComputeSetCall`, `DrInitCall`)
so each leaf WP proof runs once for both small-footprint `Spec.Tiers` and `Proof.Tiers.Spec`
(`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-! ## 1. Pure Join Helper -/

/-- Pure join combinator where memory `m` is unchanged and all join arguments are unconstrained. -/
public theorem wp_pure_group {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont ts) xs, wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m)
    (hentry : ∀ (J : Cont ts), (∀ xs, J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group (fun _ m1 => m1 = m) (fun J xs _ hm => hm ▸ hbody J xs)
    (fun J hJ => hentry J (fun xs => hJ xs m rfl))

/-- Pure join combinator specializing the join tuple to `v` with memory `m` unchanged. -/
public theorem wp_val_group {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (v : Tup Val ts)
    (hbody : ∀ (J : Cont ts), wp Γ Q X (Blocks.get (bodies (J, ())) .here v) m)
    (hentry : ∀ (J : Cont ts), J v m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group (fun xs m1 => xs = v ∧ m1 = m)
    (fun J _ _ ⟨rfl, rfl⟩ => hbody J)
    (fun J hJ => hentry J (hJ v m ⟨rfl, rfl⟩))

/-! ## 2. `M6HdrExt` Lengths, Initialization & Preservation Lemmas -/

public theorem M6ExtW2bPres.refl (ext : List (BitVec 64)) : M6ExtW2bPres ext ext :=
  fun _ _ _ => rfl

public theorem M6ExtW2bPres.trans {ext₁ ext₂ ext₃ : List (BitVec 64)}
    (h₁ : M6ExtW2bPres ext₁ ext₂) (h₂ : M6ExtW2bPres ext₂ ext₃) :
    M6ExtW2bPres ext₁ ext₃ :=
  fun k hk1 hk8 => (h₂ k hk1 hk8).trans (h₁ k hk1 hk8)

public theorem M6ExtW2bPres.set_ge8 (ext : List (BitVec 64)) {i : Nat} (hi : 8 ≤ i)
    (v : BitVec 64) : M6ExtW2bPres ext (ext.set i v) :=
  fun k _ hk8 => List.getElem?_set_ne (by omega)

public theorem M6ExtW2aPres.refl (ext : List (BitVec 64)) : M6ExtW2aPres ext ext :=
  ⟨rfl, fun _ _ _ => rfl⟩

public theorem M6ExtW2aPres.trans {ext₁ ext₂ ext₃ : List (BitVec 64)}
    (h₁ : M6ExtW2aPres ext₁ ext₂) (h₂ : M6ExtW2aPres ext₂ ext₃) :
    M6ExtW2aPres ext₁ ext₃ :=
  ⟨h₂.1.trans h₁.1, fun k hk8 hkm => (h₂.2 k hk8 hkm).trans (h₁.2 k hk8 hkm)⟩

public theorem M6ExtW2aPres.set_dr (ext : List (BitVec 64)) {i : Nat} (hi1 : 1 ≤ i) (hi8 : i < 8)
    (v : BitVec 64) : M6ExtW2aPres ext (ext.set i v) :=
  ⟨List.getElem?_set_ne (by omega), fun k hk8 _ => List.getElem?_set_ne (by omega)⟩

public theorem m6InitExt_len (sw : BitVec 64) : (m6InitExt sw).length = m6ExtWords := by
  simp only [m6InitExt, List.length_set, List.length_replicate]

public theorem m6InitExt_ok (sw : BitVec 64) : M6ExtOk (m6InitExt sw) :=
  m6InitExt_len sw

public theorem m6InitExt_initOk (sw : BitVec 64) : M6ExtInitOk (m6InitExt sw) := by
  refine ⟨m6InitExt_len sw, ?_⟩
  dsimp only [m6InitExt]
  rw [show (0 : Nat) = m6WMagic from rfl, List.getElem?_set_self]
  · simp [m6ExtMagic, m6Magic]
  · simp only [List.length_set, List.length_replicate, m6ExtWords]; decide

public theorem m6Ensure_len (sw : BitVec 64) {ext : List (BitVec 64)}
    (hlen : ext.length = m6ExtWords) :
    (m6Ensure sw ext).length = m6ExtWords := by
  unfold m6Ensure
  split
  · exact hlen
  · exact m6InitExt_len sw

public theorem m6Ensure_ok (sw : BitVec 64) {ext : List (BitVec 64)} (hok : M6ExtOk ext) :
    M6ExtOk (m6Ensure sw ext) :=
  m6Ensure_len sw hok

public theorem m6Ensure_initOk (sw : BitVec 64) {ext : List (BitVec 64)} (hok : M6ExtOk ext) :
    M6ExtInitOk (m6Ensure sw ext) := by
  unfold m6Ensure
  split
  · rename_i hmag
    exact ⟨hok, hmag⟩
  · exact m6InitExt_initOk sw

public theorem m6Ensure_of_init (sw : BitVec 64) {ext : List (BitVec 64)} (hi : M6ExtInitOk ext) :
    m6Ensure sw ext = ext := by
  have hmag : ext[0]? = some m6Magic := hi.2
  simp [m6Ensure, hmag]

public theorem m6ExtInitOk_set_pos {ext : List (BitVec 64)} (hi : M6ExtInitOk ext)
    {i : Nat} (hi0 : 0 < i) (v : BitVec 64) : M6ExtInitOk (ext.set i v) :=
  ⟨by rw [List.length_set]; exact hi.1, by rw [List.getElem?_set_ne (by omega)]; exact hi.2⟩

public theorem m6InitExt_wm_zero (sw : BitVec 64) {j : Nat} (hj1 : 26 ≤ j) (hj2 : j < 32) :
    (m6InitExt sw)[j]? = some 0#64 := by
  dsimp only [m6InitExt]
  have hj : j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat rw [List.getElem?_set_ne (by decide)]) <;>
    · rw [List.getElem?_replicate]
      dsimp only [m6ExtWords]
      rfl

public theorem m6Ensure_wm_zero (sw : BitVec 64) {ext : List (BitVec 64)} (hext : M6ExtOk ext)
    (hnot : ¬ M6ExtInitOk ext) {j : Nat} (hj1 : 26 ≤ j) (hj2 : j < 32) :
    (m6Ensure sw ext)[j]? = some 0#64 := by
  have hnmag : ext[0]? ≠ some m6Magic := fun hm => hnot ⟨hext, hm⟩
  simp only [m6Ensure, hnmag, ↓reduceIte]
  exact m6InitExt_wm_zero sw hj1 hj2

/-! ## 3. `FullHdr.At` / `wmMem` Splitting & Reassembly -/

/-- Expose `h.switched` (`cell64 (hp + 560#64)`) out of `Eq (h.At hp)`. -/
public theorem fullHdr_eq_switched_sep (h : FullHdr) (hp : BitVec 64) :
    Eq (h.At hp) =
      (cell64 (hp + m6SwitchedOff) h.switched ⋆
        (bytes hp ((FullHdr.toBytes h).take 560) ⋆
         bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568))) := by
  have hlen : (FullHdr.toBytes h).length = 1152 := FullHdr.toBytes_length h
  have hs := bytes_slice hp (FullHdr.toBytes h) 560 8 (by omega) (by rw [hlen]; decide)
  rw [FullHdr.slice_switched h] at hs
  have hsw : m6SwitchedOff = 560#64 := rfl
  have hcell : bytes (hp + 560#64) (Int.toBytes 8 h.switched.toInt) =
      cell64 (hp + m6SwitchedOff) h.switched := rfl
  rw [eq_At_eq_bytes, ← hcell]
  simpa using hs

public theorem wmMem_false_eq (hp sw : BitVec 64) (ext : List (BitVec 64)) :
    wmMem false hp sw ext =
      (array64 (hp - 2304#64) ext ⋆ cell64 (hp + m6SwitchedOff) sw) := rfl

public theorem wmMem_true_eq (hp sw : BitVec 64) (ext : List (BitVec 64)) :
    wmMem true hp sw ext = array64 (hp - 2304#64) ext := rfl

/-- Package `Eq (h.At hp)` + `array64` into `wmMem false` + rest-of-`FullHdr`, preserving frame. -/
public theorem hdr_ext_to_wmMem_false (h : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) =
      (wmMem false hp h.switched ext ⋆
        (bytes hp ((FullHdr.toBytes h).take 560) ⋆
         bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568) ⋆ R)) := by
  rw [fullHdr_eq_switched_sep h hp, wmMem_false_eq]
  funext m
  exact propext ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

/-! ## 4. Parameterized Internal-Callee Interfaces (`Spec.Tiers` & `Shim`) -/

/-- Parameterized contract for `kissat_tiers_init`. -/
@[expose] public def initSpecFor
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ Ok hp sw R ∧ (wmMem false hp sw ext ⋆ R) m ∧
      ∀ m', (wmMem false hp sw (m6InitExt sw) ⋆ R) m' → Q () m'

/-- Parameterized callee capability for `kissat_tiers_init`. -/
public abbrev InitCall (Γ : Env) (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop) : Prop :=
  Γ.Has "kissat_tiers_init" (initSpecFor Ok)

/-- `PostExt`-parameterized contract for `kissat_tiers_init`. -/
@[expose] public def initWithSpecFor
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop)
    (PostExt : BitVec 64 → List (BitVec 64) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ Ok hp sw R ∧ (wmMem false hp sw ext ⋆ R) m ∧
      ∀ ext' m', M6ExtOk ext' → M6ExtInitOk ext' → PostExt sw ext' →
        (wmMem false hp sw ext' ⋆ R) m' → Q () m'

public abbrev InitWithCall (Γ : Env)
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop)
    (PostExt : BitVec 64 → List (BitVec 64) → Prop) : Prop :=
  Γ.Has "kissat_tiers_init" (initWithSpecFor Ok PostExt)

public theorem InitCall.toWith {Γ : Env} {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    (h : InitCall Γ Ok) :
    InitWithCall Γ Ok (fun sw ext' => ext' = m6InitExt sw) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, R, hext, hok, hm, hQ⟩
  refine h (hp, ()) m Q X ⟨sw, ext, R, hext, hok, hm, fun m' hm' => ?_⟩
  exact hQ (m6InitExt sw) m' (m6InitExt_ok sw) (m6InitExt_initOk sw) rfl hm'

/-- Parameterized contract for `kissat_tiers_ensure_init` directly on `wmMem`. -/
@[expose] public def ensureWmSpecFor
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (init : Bool) (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧ (init = false → Ok hp sw R) ∧
      (wmMem init hp sw ext ⋆ R) m ∧
      ∀ m', (wmMem init hp sw (m6Ensure sw ext) ⋆ R) m' → Q () m'

/-- Parameterized callee capability for `kissat_tiers_ensure_init` directly on `wmMem`. -/
public abbrev EnsureWmCall (Γ : Env) (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop) : Prop :=
  Γ.Has "kissat_tiers_ensure_init" (ensureWmSpecFor Ok)

/-- Fixed-`init` variant of `ensureWmSpecFor` for legacy `Shim` calls (`init = false`). -/
@[expose] public def ensureWmOnSpecFor (init : Bool)
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧ (init = false → Ok hp sw R) ∧
      (wmMem init hp sw ext ⋆ R) m ∧
      ∀ m', (wmMem init hp sw (m6Ensure sw ext) ⋆ R) m' → Q () m'

public abbrev EnsureWmOnCall (init : Bool) (Γ : Env)
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop) : Prop :=
  Γ.Has "kissat_tiers_ensure_init" (ensureWmOnSpecFor init Ok)

public theorem EnsureWmCall.on {Γ : Env} {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    (h : EnsureWmCall Γ Ok) (init : Bool) : EnsureWmOnCall init Γ Ok := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, R, hext, hinit, hok, hm, hQ⟩
  exact h (hp, ()) m Q X ⟨init, sw, ext, R, hext, hinit, hok, hm, hQ⟩

/-- `PostExt`-parameterized contract for `kissat_tiers_ensure_init` on `Eq (h.At hp) ⋆ array64`. -/
@[expose] public def ensureWithSpecFor
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (PostExt : FullHdr → List (BitVec 64) → List (BitVec 64) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ Ok hp h R ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' →
        (M6ExtInitOk ext → ext' = ext) → PostExt h ext ext' →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m'

public abbrev EnsureWithCall (Γ : Env)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (PostExt : FullHdr → List (BitVec 64) → List (BitVec 64) → Prop) : Prop :=
  Γ.Has "kissat_tiers_ensure_init" (ensureWithSpecFor Ok PostExt)

public theorem EnsureWithCall.weaken {Γ : Env}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {Post1 Post2 : FullHdr → List (BitVec 64) → List (BitVec 64) → Prop}
    (h : EnsureWithCall Γ Ok Post1)
    (hw : ∀ h ext ext', Post1 h ext ext' → Post2 h ext ext') :
    EnsureWithCall Γ Ok Post2 := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hd, ext, R, hgeom, hok, hm, hQ⟩
  exact h (hp, ()) m Q X ⟨hd, ext, R, hgeom, hok, hm, fun ext' m' hg' hi' heq hp1 hm' =>
    hQ ext' m' hg' hi' heq (hw hd ext ext' hp1) hm'⟩

/-- `PostExt`-parameterized fixed-`init` contract for `kissat_tiers_ensure_init` on `wmMem`. -/
@[expose] public def ensureWmOnWithSpecFor (init : Bool)
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop)
    (PostExt : BitVec 64 → List (BitVec 64) → List (BitVec 64) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧ (init = false → Ok hp sw R) ∧
      (wmMem init hp sw ext ⋆ R) m ∧
      ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
        M6ExtOk ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → ext' = ext) →
        PostExt sw ext ext' → (wmMem init hp sw ext' ⋆ R) m' → Q () m'

public abbrev EnsureWmOnWithCall (init : Bool) (Γ : Env)
    (Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop)
    (PostExt : BitVec 64 → List (BitVec 64) → List (BitVec 64) → Prop) : Prop :=
  Γ.Has "kissat_tiers_ensure_init" (ensureWmOnWithSpecFor init Ok PostExt)

public theorem EnsureWmCall.onWith {Γ : Env} {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop}
    (h : EnsureWmCall Γ Ok) (init : Bool) :
    EnsureWmOnWithCall init Γ Ok (fun sw ext ext' => ext' = m6Ensure sw ext) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, R, hext, hinit, hok, hm, hQ⟩
  refine h (hp, ()) m Q X ⟨init, sw, ext, R, hext, hinit, hok, hm, fun m' hm' => ?_⟩
  exact hQ (m6Ensure sw ext) m' (m6Ensure_ok sw hext) (m6Ensure_initOk sw hext)
    (fun hi => m6Ensure_of_init sw hi) rfl hm'

/-- Parameterized contract for `kissat_tiers_ensure_init` on `Eq (h.At hp) ⋆ array64`. -/
@[expose] public def ensureSpecFor
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ Ok hp h R ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m', (Eq (h.At hp) ⋆ array64 (hp - 2304#64) (m6Ensure h.switched ext) ⋆ R) m' → Q () m'

/-- Parameterized callee capability for `kissat_tiers_ensure_init` on `Eq (h.At hp) ⋆ array64`. -/
public abbrev EnsureCall (Γ : Env) (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) : Prop :=
  Γ.Has "kissat_tiers_ensure_init" (ensureSpecFor Ok)

public theorem EnsureCall.toWith {Γ : Env} {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    (h : EnsureCall Γ Ok) :
    EnsureWithCall Γ Ok (fun hd ext ext' => ext' = m6Ensure hd.switched ext) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hd, ext, R, hgeom, hok, hm, hQ⟩
  refine h (hp, ()) m Q X ⟨hd, ext, R, hgeom, hok, hm, fun m' hm' => ?_⟩
  exact hQ (m6Ensure hd.switched ext) m' ⟨hgeom.cfg, m6Ensure_len hd.switched hgeom.len⟩
    (m6Ensure_initOk hd.switched hgeom.len) (fun hi => m6Ensure_of_init hd.switched hi) rfl hm'

public theorem EnsureCall.toWithTrue {Γ : Env} {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    (h : EnsureCall Γ Ok) :
    EnsureWithCall Γ Ok (fun _ _ _ => True) :=
  h.toWith.weaken fun _ _ _ _ => trivial

/-- Header update relation for small-footprint `Spec.Tiers`: only `tier1`/`tier2` change. -/
@[expose] public def TierHdrUpd (h h' : FullHdr) : Prop :=
  ∃ t1' t2', h' = (h.set_tier1 t1').set_tier2 t2'

public theorem tierHdrUpd_refl (h : FullHdr) : TierHdrUpd h h := by
  refine ⟨h.tier1, h.tier2, ?_⟩
  cases h; rfl

public theorem tierHdrUpd_trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : TierHdrUpd h₁ h₂) (h₂₃ : TierHdrUpd h₂ h₃) : TierHdrUpd h₁ h₃ := by
  rcases h₁₂ with ⟨t1, t2, rfl⟩
  rcases h₂₃ with ⟨t1', t2', rfl⟩
  refine ⟨t1', t2', ?_⟩
  cases h₁; rfl

/-- `TierHdrUpd` lifted to `(h, R)` updates where the frame predicate `R` stays fixed. -/
@[expose] public def TierHdrUpdR (h : FullHdr) (R : Mem 64 → Prop)
    (h' : FullHdr) (R' : Mem 64 → Prop) : Prop :=
  TierHdrUpd h h' ∧ R' = R

public theorem tierHdrUpdR_refl (h : FullHdr) (R : Mem 64 → Prop) : TierHdrUpdR h R h R :=
  ⟨tierHdrUpd_refl h, rfl⟩

/-- Abstract laws for `W2b`-preserving extension updates (`Spec.Tiers` or `Proof.Spec`). -/
public structure W2bPresLaws (W2b : List (BitVec 64) → List (BitVec 64) → Prop) : Prop where
  refl : ∀ ext, W2b ext ext
  trans : ∀ {a b c}, W2b a b → W2b b c → W2b a c
  set_ge8 : ∀ ext {i : Nat}, 8 ≤ i → ∀ v, W2b ext (ext.set i v)

public theorem specTiersW2bLaws : W2bPresLaws M6ExtW2bPres :=
  ⟨M6ExtW2bPres.refl, M6ExtW2bPres.trans, fun ext _ hi v => M6ExtW2bPres.set_ge8 ext hi v⟩

/-- Abstract laws for `W2a`-preserving extension updates (`Spec.Tiers` or `Proof.Spec`). -/
public structure W2aPresLaws (W2a : List (BitVec 64) → List (BitVec 64) → Prop) : Prop where
  refl : ∀ ext, W2a ext ext
  trans : ∀ {a b c}, W2a a b → W2a b c → W2a a c
  set_dr : ∀ ext {i : Nat}, 1 ≤ i → i < 8 → ∀ v, W2a ext (ext.set i v)

public theorem specTiersW2aLaws : W2aPresLaws M6ExtW2aPres :=
  ⟨M6ExtW2aPres.refl, M6ExtW2aPres.trans, fun ext _ h1 h8 v => M6ExtW2aPres.set_dr ext h1 h8 v⟩

/-- Parameterized contract for `kissat_sync_tier_limits`. -/
@[expose] public def syncSpecFor
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ M6ExtInitOk ext ∧ Ok hp h R ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ h' R' ext' m', Upd h R h' R' → M6Geom hp ext' → M6ExtInitOk ext' →
        W2b ext ext' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R') m' → Q () m'

/-- Parameterized callee capability for `kissat_sync_tier_limits`. -/
public abbrev SyncCall (Γ : Env)
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop) : Prop :=
  Γ.Has "kissat_sync_tier_limits" (syncSpecFor W2b Ok Upd)

/-- Parameterized contract for `kissat_compute_tier_limits_mode`. -/
@[expose] public def computeModeSpecFor
    (InitPost : List (BitVec 64) → List (BitVec 64) → Prop)
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [] :=
  fun (hp, _st, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ Ok hp h R ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ h' R' ext' m', Upd h R h' R' → M6Geom hp ext' → InitPost ext ext' →
        (M6ExtInitOk ext → W2b ext ext') →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R') m' → Q () m'

/-- Parameterized callee capability for `kissat_compute_tier_limits_mode`. -/
public abbrev ComputeModeCall (Γ : Env)
    (InitPost : List (BitVec 64) → List (BitVec 64) → Prop)
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop) : Prop :=
  Γ.Has "kissat_compute_tier_limits_mode" (computeModeSpecFor InitPost W2b Ok Upd)

/-- Parameterized contract for `kissat_compute_and_set_tier_limits`. -/
@[expose] public def computeSetSpecFor
    (InitPost : List (BitVec 64) → List (BitVec 64) → Prop)
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ Ok hp h R ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ h' R' ext' m', Upd h R h' R' → M6Geom hp ext' → InitPost ext ext' →
        (M6ExtInitOk ext → W2b ext ext') →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R') m' → Q () m'

/-- Parameterized callee capability for `kissat_compute_and_set_tier_limits`. -/
public abbrev ComputeSetCall (Γ : Env)
    (InitPost : List (BitVec 64) → List (BitVec 64) → Prop)
    (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → (Mem 64 → Prop) → FullHdr → (Mem 64 → Prop) → Prop) : Prop :=
  Γ.Has "kissat_compute_and_set_tier_limits" (computeSetSpecFor InitPost W2b Ok Upd)

/-- Parameterized contract for `kissat_decision_rate_init`. -/
@[expose] public def drInitSpecFor
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → FullHdr → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ Ok hp h R ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ h' ext' m', Upd h h' → M6Geom hp ext' → M6ExtInitOk ext' →
        (M6ExtInitOk ext → W2a ext ext') →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q () m'

/-- Parameterized callee capability for `kissat_decision_rate_init`. -/
public abbrev DrInitCall (Γ : Env)
    (W2a : List (BitVec 64) → List (BitVec 64) → Prop)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (Upd : FullHdr → FullHdr → Prop) : Prop :=
  Γ.Has "kissat_decision_rate_init" (drInitSpecFor W2a Ok Upd)

public theorem initCall_of_spec {Γ : Env} (hInit : Γ.Has "kissat_tiers_init" tiersInitSpec) :
    InitCall Γ (fun _ _ _ => True) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, R, hext, _, hm, hQ⟩
  exact hInit (hp, ()) m Q X ⟨sw, ext, R, hext, hm, hQ⟩

public theorem ensureWmCall_of_spec {Γ : Env}
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    EnsureWmCall Γ (fun _ _ _ => True) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨init, sw, ext, R, hext, hinit, _, hm, hQ⟩
  exact hEnsure (hp, ()) m Q X ⟨init, sw, ext, R, hext, hinit, hm, hQ⟩

public theorem ensureCall_of_spec {Γ : Env}
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec) :
    EnsureCall Γ (fun _ _ _ => True) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, _, hm, hQ⟩
  apply hEnsure (hp, ()) m Q X
  refine ⟨false, h.switched, ext,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
     bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568) ⋆ R),
    hgeom.len, Bool.noConfusion, ?_, ?_⟩
  · rw [hdr_ext_to_wmMem_false] at hm
    exact hm
  · intro m' hm'
    apply hQ m'
    rw [hdr_ext_to_wmMem_false]
    exact hm'

public theorem syncCall_of_spec {Γ : Env}
    (hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec) :
    SyncCall Γ M6ExtW2bPres (fun _ _ _ => True) TierHdrUpdR := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, hi, _, hm, hQ⟩
  apply hSync (hp, ()) m Q X
  refine ⟨h, ext, R, hgeom, hm, ?_⟩
  intro m' hm'
  rw [m6Ensure_of_init h.switched hi] at hm'
  exact hQ (syncTierHdr h.switched h ext) R ext m'
    ⟨⟨_, _, rfl⟩, rfl⟩ hgeom hi (M6ExtW2bPres.refl ext) hm'

public theorem computeModeCall_of_spec {Γ : Env}
    (hMode : Γ.Has "kissat_compute_tier_limits_mode" computeTierLimitsModeSpec) :
    ComputeModeCall Γ (fun _ ext' => M6ExtInitOk ext') M6ExtW2bPres
      (fun _ _ _ => True) TierHdrUpdR := by
  rintro ⟨hp, st, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, _, hm, hQ⟩
  apply hMode (hp, st, ()) m Q X
  refine ⟨h, ext, R, hgeom, hm, ?_⟩
  intro t1' t2' ext' m' hgeom' hi' hpres hm'
  exact hQ ((h.set_tier1 t1').set_tier2 t2') R ext' m' ⟨⟨t1', t2', rfl⟩, rfl⟩ hgeom' hi' hpres hm'

public theorem computeSetCall_of_spec {Γ : Env}
    (hComp : Γ.Has "kissat_compute_and_set_tier_limits" computeAndSetTierLimitsSpec) :
    ComputeSetCall Γ (fun _ ext' => M6ExtInitOk ext') M6ExtW2bPres
      (fun _ _ _ => True) TierHdrUpdR := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, _, hm, hQ⟩
  apply hComp (hp, ()) m Q X
  refine ⟨h, ext, R, hgeom, hm, ?_⟩
  intro t1' t2' ext' m' hgeom' hi' hpres hm'
  exact hQ ((h.set_tier1 t1').set_tier2 t2') R ext' m' ⟨⟨t1', t2', rfl⟩, rfl⟩ hgeom' hi' hpres hm'

public theorem drInitCall_of_spec {Γ : Env}
    (hDr : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec) :
    DrInitCall Γ M6ExtW2aPres (fun _ _ _ => True) Eq := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, R, hgeom, _, hm, hQ⟩
  apply hDr (hp, ()) m Q X
  refine ⟨h, ext, R, hgeom, hm, ?_⟩
  intro ext' m' hgeom' hi' hpres hm'
  exact hQ h ext' m' rfl hgeom' hi' hpres hm'

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
