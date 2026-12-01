/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.Inv
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzeHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_watch
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_assign
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_mtf
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze_clause
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze

/-!
# Definition DFa1 Compatibility Shim (`Proof.Definition.ShimFa1`)

Bridges rows `12–20` (`9` fidelity K6 kitten-clone functions) from canonical
`Proofs/Definition/*` WP proofs to legacy `FullMem` specs (`Proof.Definition.Spec`) via
`ShimCommon` (`0` legacy `WpFid*` imports, `0` witness construction).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa1

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
open LeanQbe.T.Examples.Kissat.Proofs.Definition

private def fa1Fr (hp : BitVec 64) (h : FullHdr) (len : Nat) (R : Mem 64 → Prop) : Prop :=
  ∃ (c : FullCfg) (s : FullState) (R0 : Mem 64 → Prop),
    hp = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧ len = c.scratch_cap ∧
    R = (scrRest c s ⋆ R0)

private theorem fa1_open_m8ScrSt {c : FullCfg} {s : FullState} {scr scr' : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c
      { m8ScrSt s scr with
        scratch := { (m8ScrSt s scr).scratch with scratch_buf := scr' } } ⋆ R0) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆
      array (t := i32) (toFullHdr c s).scratch_buf scr' ⋆ (scrRest c s ⋆ R0)) m := by
  rw [m8ScrSt_upd] at hm
  rw [fullMem_eq_hdr_scr, toFullHdr_m8ScrSt, m8ScrSt_buf,
    show scrRest c (m8ScrSt s scr') = scrRest c s from rfl] at hm
  simpa only [Std.ExtHashMap.sep_assoc] using hm

private theorem fa1_has_add_ticks (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" fidK6AddTicksSpec) :
    Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith fa1Fr) := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨h, scr, R, hmin, ⟨c, s, R0, rfl, rfl, hlen, hsl, rfl⟩, hm, hQ⟩
  have hlen' : (m8ScrSt s scr).LengthsOk c := m8ScrSt_lengthsOk hlen hsl
  have hm' : (FullMem c (m8ScrSt s scr) ⋆ R0) m := fullMem_close_scr hm
  refine hTicks (c.hdr, delta, ()) m Q X
    ⟨c, m8ScrSt s scr, R0, rfl, hlen', by unfold fidK6MinLen at hmin; omega, hm',
      fun tk' m' hm'' => ?_⟩
  exact hQ tk' m' (fa1_open_m8ScrSt hm'')

private theorem fa1_has_assign (Γ : Env)
    (hAssign : Γ.Has "kissat_def_kitten_assign" fidK6AssignSpec) :
    Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith fa1Fr) := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, ⟨c, s, R0, rfl, rfl, hlen, hsl, rfl⟩, hm, hQ⟩
  have hlen' : (m8ScrSt s scr).LengthsOk c := m8ScrSt_lengthsOk hlen hsl
  have hm' : (FullMem c (m8ScrSt s scr) ⋆ R0) m := fullMem_close_scr hm
  refine hAssign (c.hdr, lit, rsn, ()) m Q X
    ⟨c, m8ScrSt s scr, R0, rfl, hlen', by rw [m8ScrSt_buf]; exact (fidK6BufOk_iff scr).mp hok, hm',
      fun scr' m' hlen'' hpres hm'' => ?_⟩
  exact hQ scr' m' (hlen''.trans hsl.symm)
    (fun idx hidx => hpres idx (by omega)) (fa1_open_m8ScrSt hm'')

private theorem fa1_has_ana_cl (Γ : Env)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" fidK6AnaClSpec) :
    Γ.Has "kissat_def_kitten_analyze_clause" (defKittenAnaClSpecWith fa1Fr) := by
  rintro ⟨hp, cid, sv, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, ⟨c, s, R0, rfl, rfl, hlen, hsl, rfl⟩, hm, hQ⟩
  have hlen' : (m8ScrSt s scr).LengthsOk c := m8ScrSt_lengthsOk hlen hsl
  have hm' : (FullMem c (m8ScrSt s scr) ⋆ R0) m := fullMem_close_scr hm
  refine hAnaCl (c.hdr, cid, sv, ()) m Q X
    ⟨c, m8ScrSt s scr, R0, rfl, hlen', by rw [m8ScrSt_buf]; exact (fidK6BufOk_iff scr).mp hok, hm',
      fun scr' m' hlen'' hpres hm'' => ?_⟩
  exact hQ scr' m' (hlen''.trans hsl.symm)
    (fun idx hidx => hpres idx (by omega)) (fa1_open_m8ScrSt hm'')

private theorem fa1_has_backtrack (Γ : Env)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" fidK6BacktrackSpec) :
    Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith fa1Fr) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, ⟨c, s, R0, rfl, rfl, hlen, hsl, rfl⟩, hm, hQ⟩
  have hlen' : (m8ScrSt s scr).LengthsOk c := m8ScrSt_lengthsOk hlen hsl
  have hm' : (FullMem c (m8ScrSt s scr) ⋆ R0) m := fullMem_close_scr hm
  refine hBt (c.hdr, tl, ()) m Q X
    ⟨c, m8ScrSt s scr, R0, rfl, hlen', by rw [m8ScrSt_buf]; exact (fidK6BufOk_iff scr).mp hok, hm',
      fun scr' m' hlen'' hpres hm'' => ?_⟩
  exact hQ scr' m' (hlen''.trans hsl.symm)
    (fun idx hidx => hpres idx (by omega)) (fa1_open_m8ScrSt hm'')

private theorem fa1_has_mtf (Γ : Env)
    (hMtf : Γ.Has "kissat_def_kitten_mtf" fidK6MtfSpec) :
    Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith fa1Fr) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, ⟨c, s, R0, rfl, rfl, hlen, hsl, rfl⟩, hm, hQ⟩
  have hlen' : (m8ScrSt s scr).LengthsOk c := m8ScrSt_lengthsOk hlen hsl
  have hm' : (FullMem c (m8ScrSt s scr) ⋆ R0) m := fullMem_close_scr hm
  refine hMtf (c.hdr, v, ()) m Q X
    ⟨c, m8ScrSt s scr, R0, rfl, hlen', by rw [m8ScrSt_buf]; exact (fidK6BufOk_iff scr).mp hok, hm',
      fun scr' m' hlen'' hpres hm'' => ?_⟩
  exact hQ scr' m' (hlen''.trans hsl.symm)
    (fun idx hidx => hpres idx (by omega)) (fa1_open_m8ScrSt hm'')

private theorem fa1_has_watch (Γ : Env)
    (hWatch : Γ.Has "kissat_def_kitten_watch" fidK6WatchSpec) :
    Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith fa1Fr) := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X
    ⟨h, scr, R, hok, ⟨c, s, R0, rfl, rfl, hlen, hsl, rfl⟩, hm, hQ⟩
  have hlen' : (m8ScrSt s scr).LengthsOk c := m8ScrSt_lengthsOk hlen hsl
  have hm' : (FullMem c (m8ScrSt s scr) ⋆ R0) m := fullMem_close_scr hm
  refine hWatch (c.hdr, cid, l0, l1, sz, ()) m Q X
    ⟨c, m8ScrSt s scr, R0, rfl, hlen', by rw [m8ScrSt_buf]; exact (fidK6BufOk_iff scr).mp hok, hm',
      fun scr' m' hlen'' hpres hm'' => ?_⟩
  exact hQ scr' m' (hlen''.trans hsl.symm)
    (fun idx hidx => hpres idx (by omega)) (fa1_open_m8ScrSt hm'')

public theorem kissat_def_kitten_max_vars_impl (Γ : Env) :
    ∀ a m Q X, fidBveK6MvSpec a m Q X →
      Func.wp Γ kissat_def_kitten_max_vars_body a m Q X :=
  fun a m Q X h => Proofs.Definition.kissat_def_kitten_max_vars_wp Γ a m Q X
    (max_vars_legacy_le a m Q X h)

public theorem kissat_def_kitten_add_ticks_impl (Γ : Env) :
    ∀ a m Q X, fidK6AddTicksSpec a m Q X →
      Func.wp Γ kissat_def_kitten_add_ticks_body a m Q X :=
  fun a m Q X h => Proofs.Definition.kissat_def_kitten_add_ticks_wp Γ a m Q X
    (add_ticks_legacy_le a m Q X h)

public theorem kissat_def_kitten_watch_impl (Γ : Env) :
    ∀ a m Q X, fidK6WatchSpec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_body a m Q X :=
  fun a m Q X h => Proofs.Definition.kissat_def_kitten_watch_wp Γ a m Q X
    (watch_legacy_le a m Q X h)

public theorem kissat_def_kitten_assign_impl (Γ : Env) :
    ∀ a m Q X, fidK6AssignSpec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_body a m Q X :=
  fun a m Q X h => Proofs.Definition.kissat_def_kitten_assign_wp Γ a m Q X
    (assign_legacy_le a m Q X h)

public theorem kissat_def_kitten_mtf_impl (Γ : Env) :
    ∀ a m Q X, fidK6MtfSpec a m Q X →
      Func.wp Γ kissat_def_kitten_mtf_body a m Q X :=
  fun a m Q X h => Proofs.Definition.kissat_def_kitten_mtf_wp Γ a m Q X
    (mtf_legacy_le a m Q X h)

public theorem kissat_def_kitten_backtrack_impl (Γ : Env) :
    ∀ a m Q X, fidK6BacktrackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_body a m Q X :=
  fun a m Q X h => Proofs.Definition.kissat_def_kitten_backtrack_wp Γ a m Q X
    (backtrack_legacy_le a m Q X h)

public theorem kissat_def_kitten_propagate_impl (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" fidK6AddTicksSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" fidK6AssignSpec) :
    ∀ a m Q X, fidK6PropSpec a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine Proofs.Definition.kissat_def_kitten_propagate_wp_framed Γ fa1Fr
    (fa1_has_add_ticks Γ hTicks) (fa1_has_assign Γ hAssign) (c.hdr, ()) m Q X
    ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok,
      ⟨c, s, R, rfl, rfl, hlen, hsl, rfl⟩, fullMem_open_scr hm, ?_⟩
  intro r scr' m' hok' hlen' h1 h2 h3 h4 h5 h6 hm'
  exact hQ r scr' m' hok' (hlen'.trans hsl) h1 h2 h3 h4 h5 h6 (fullMem_close_scr hm')

public theorem kissat_def_kitten_analyze_clause_impl (Γ : Env) :
    ∀ a m Q X, fidK6AnaClSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_body a m Q X :=
  fun a m Q X h => Proofs.Definition.kissat_def_kitten_analyze_clause_wp Γ a m Q X
    (analyze_clause_legacy_le a m Q X h)

public theorem kissat_def_kitten_analyze_impl (Γ : Env)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" fidK6AnaClSpec)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" fidK6BacktrackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf" fidK6MtfSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" fidK6WatchSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" fidK6AssignSpec) :
    ∀ a m Q X, fidK6AnalyzeSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X := by
  rintro ⟨hp, confl_cid, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine Proofs.Definition.kissat_def_kitten_analyze_wp_framed Γ fa1Fr
    (fa1_has_ana_cl Γ hAnaCl) (fa1_has_backtrack Γ hBt) (fa1_has_mtf Γ hMtf)
    (fa1_has_watch Γ hWatch) (fa1_has_assign Γ hAssign) (c.hdr, confl_cid, ()) m Q X
    ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s ⋆ R, hok,
      ⟨c, s, R, rfl, rfl, hlen, hsl, rfl⟩, fullMem_open_scr hm, ?_⟩
  intro ok scr' m' hok' hlen' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hm'
  exact hQ ok scr' m' hok' (hlen'.trans hsl) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    (fullMem_close_scr hm')

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa1
