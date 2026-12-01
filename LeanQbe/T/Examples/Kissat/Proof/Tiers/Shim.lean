module

public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Config.Base
import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_ensure_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_sync_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_compute_tier_limits_mode
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_compute_and_set_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_update_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_record_glue_used
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_tier1_limit
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_tier2_limit
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_delaying
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_bump_delay
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_reduce_delay
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_watermark
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_set_watermark
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_update
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_allow
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.MemLemmas

namespace LeanQbe.T.Examples.Kissat.Proof.Tiers.Shim

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proof.Spec

private theorem fullM6HdrMem_hdr_ext64 (c : FullCfg) (ext : List (BitVec 64)) (s : FullState)
    (R : Mem 64 → Prop) :
    FullM6HdrMem c ext s ⋆ R =
      (Eq ((LegacyBridge.toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
        (LegacyBridge.FullArrs c s ⋆ R)) :=
  LegacyBridge.fullM6HdrMem_hdr_ext c ext s R

private theorem legacyW2bLaws : W2bPresLaws Proof.Spec.M6ExtW2bPres :=
  ⟨Proof.Spec.M6ExtW2bPres.refl, Proof.Spec.M6ExtW2bPres.trans,
    fun _ _ hi v => Proof.Spec.M6ExtW2bPres.set_ge8 v hi⟩

private theorem legacyW2aLaws : W2aPresLaws Proof.Spec.M6ExtW2aPres :=
  ⟨Proof.Spec.M6ExtW2aPres.refl, Proof.Spec.M6ExtW2aPres.trans,
    fun _ _ h1 h8 v => Proof.Spec.M6ExtW2aPres.set_w2b v h1 h8⟩

private def LegacyWmOk (hp sw : BitVec 64) (Rwm : Mem 64 → Prop) : Prop :=
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    let h := LegacyBridge.toFullHdr c s
    hp = c.hdr ∧ sw = h.switched ∧ FullM6HdrCfgOk c ∧ FullState.LengthsOk c s ∧
      Rwm = (bytes hp ((FullHdr.toBytes h).take 560) ⋆
        bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568) ⋆
        (LegacyBridge.FullArrs c s ⋆ R))

private def SingleOk (c : FullCfg) (s : FullState) (R : Mem 64 → Prop)
    (hp : BitVec 64) (h : FullHdr) (Rfull : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧ h = LegacyBridge.toFullHdr c s ∧ Rfull = (LegacyBridge.FullArrs c s ⋆ R)

private def FixedOk (c : FullCfg) (s₀ : FullState) (R : Mem 64 → Prop)
    (hp : BitVec 64) (h : FullHdr) (Rfull : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧ ∃ s, s.core = s₀.core ∧ FullState.LengthsOk c s ∧ M6HdrScratchPres s₀ s ∧
    h = LegacyBridge.toFullHdr c s ∧ Rfull = (LegacyBridge.FullArrs c s ⋆ R)

private def FixedUpd (c : FullCfg) (s₀ : FullState) (R : Mem 64 → Prop)
    (h₁ : FullHdr) (R₁ : Mem 64 → Prop)
    (h₂ : FullHdr) (R₂ : Mem 64 → Prop) : Prop :=
  (h₂ = h₁ ∧ R₂ = R₁) ∨ (FixedOk c s₀ R c.hdr h₁ R₁ → FixedOk c s₀ R c.hdr h₂ R₂)

private theorem fixedUpd_refl (c : FullCfg) (s₀ : FullState) (R : Mem 64 → Prop)
    (h : FullHdr) (Rh : Mem 64 → Prop) : FixedUpd c s₀ R h Rh h Rh :=
  Or.inl ⟨rfl, rfl⟩

private theorem fixedOk_self {c : FullCfg} {s₀ : FullState} {R : Mem 64 → Prop}
    (hlen : FullState.LengthsOk c s₀) :
    FixedOk c s₀ R c.hdr (LegacyBridge.toFullHdr c s₀) (LegacyBridge.FullArrs c s₀ ⋆ R) :=
  ⟨rfl, s₀, rfl, hlen, M6HdrScratchPres.refl s₀, rfl, rfl⟩

private theorem scratchPres_trans {s₀ s₁ s₂ : FullState}
    (h₀₁ : M6HdrScratchPres s₀ s₁) (h₁₂ : M6HdrScratchPres s₁ s₂) :
    M6HdrScratchPres s₀ s₂ := by
  rcases h₀₁ with ⟨⟨⟨hl1, he1⟩, hw1a, hw2a, htm1, hsb1, ha1, hr1, hss1⟩, hd1, hdl1⟩
  rcases h₁₂ with ⟨⟨⟨hl2, he2⟩, hw1b, hw2b, htm2, hsb2, ha2, hr2, hss2⟩, hd2, hdl2⟩
  exact ⟨⟨⟨hl2.trans hl1, he2.trans he1⟩, hw1b.trans hw1a, hw2b.trans hw2a,
    htm2.trans htm1, hsb2.trans hsb1, ha2.trans ha1, hr2.trans hr1, hss2.trans hss1⟩,
    hd2.trans hd1, hdl2.trans hdl1⟩

private theorem scratchLengthsOk_with_tiers_ticks {c : FullCfg} {s : FullState}
    (hlen : FullState.LengthsOk c s) (t1 t2 st : BitVec 64) :
    FullState.LengthsOk c
      { s with scratch := { s.scratch with tier1 := t1, tier2 := t2, search_ticks := st } } :=
  ⟨hlen.core_ok, ⟨hlen.scratch_ok.walk_vals_len, hlen.scratch_ok.phases_len,
    hlen.scratch_ok.phases_target_len, hlen.scratch_ok.phases_best_len,
    hlen.scratch_ok.walk_best_len, hlen.scratch_ok.heap_len_arr, hlen.scratch_ok.pos_len,
    hlen.scratch_ok.shrink_stk_len, hlen.scratch_ok.q_prev_len, hlen.scratch_ok.q_next_len,
    hlen.scratch_ok.q_stamp_len, hlen.scratch_ok.wsort_len, hlen.scratch_ok.work_stk1_len,
    hlen.scratch_ok.work_stk2_len, hlen.scratch_ok.tarjan_mark_len,
    hlen.scratch_ok.tarjan_reach_len, hlen.scratch_ok.score_len, hlen.scratch_ok.sim_sig_len,
    hlen.scratch_ok.glue_used_len, hlen.scratch_ok.last_learned_len,
    hlen.scratch_ok.delayed_len_arr, hlen.scratch_ok.red_refs_len,
    hlen.scratch_ok.extend_stk_len, hlen.scratch_ok.scratch_buf_len⟩⟩

private theorem extOk_of_legacy {ext : List (BitVec 64)} (h : M6HdrExtOk ext) : M6ExtOk ext :=
  h.len

private theorem extOk_to_legacy {ext : List (BitVec 64)} (h : M6ExtOk ext) : M6HdrExtOk ext :=
  M6HdrExtOk.of_len h

private theorem f64u_from_has {Γ : Env} (hDeps : Γ.Sat Proof.Float64.Spec.specs) :
    Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
  hDeps.has (e := ⟨"f64u_from_u64", [i64], [i64], Proof.Float64.Spec.f64uPure1Spec, true⟩)
    (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure1Spec_xfree

private theorem f64u_to_has {Γ : Env} (hDeps : Γ.Sat Proof.Float64.Spec.specs) :
    Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
  hDeps.has (e := ⟨"f64u_to_u64", [i64], [i64], Proof.Float64.Spec.f64uPure1Spec, true⟩)
    (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure1Spec_xfree

private theorem f64u_add_has {Γ : Env} (hDeps : Γ.Sat Proof.Float64.Spec.specs) :
    Γ.Has "f64u_add" Spec.Float64.f64uAddSpec :=
  hDeps.has (e := ⟨"f64u_add", [i64, i64], [i64], Proof.Float64.Spec.f64uPure2Spec, true⟩)
    (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure2Spec_xfree

private theorem f64u_sub_has {Γ : Env} (hDeps : Γ.Sat Proof.Float64.Spec.specs) :
    Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
  hDeps.has (e := ⟨"f64u_sub", [i64, i64], [i64], Proof.Float64.Spec.f64uPure2Spec, true⟩)
    (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure2Spec_xfree

private theorem f64u_mul_has {Γ : Env} (hDeps : Γ.Sat Proof.Float64.Spec.specs) :
    Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
  hDeps.has (e := ⟨"f64u_mul", [i64, i64], [i64], Proof.Float64.Spec.f64uPure2Spec, true⟩)
    (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure2Spec_xfree

private theorem f64u_div_has {Γ : Env} (hDeps : Γ.Sat Proof.Float64.Spec.specs) :
    Γ.Has "f64u_div" Spec.Float64.f64uDivSpec :=
  hDeps.has (e := ⟨"f64u_div", [i64, i64], [i64], Proof.Float64.Spec.f64uPure2Spec, true⟩)
    (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure2Spec_xfree

private theorem legacyInitCall {Γ : Env}
    (hInit : Γ.Has "kissat_tiers_init" m6HdrInitSpec) :
    InitWithCall Γ LegacyWmOk (fun _ _ => True) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, Rwm, hext, ⟨c, s, R, hhp, hsw, hcfg, hlen, rfl⟩, hm, hQ⟩
  subst hhp; subst hsw
  rw [← hdr_ext_to_wmMem_false, ← fullM6HdrMem_hdr_ext64] at hm
  refine hInit (c.hdr, ()) m Q X (m6HdrInitSpec_of hcfg (extOk_to_legacy hext) hlen hm ?_)
  intro ext' m' hi' hm'
  rw [fullM6HdrMem_hdr_ext64, hdr_ext_to_wmMem_false] at hm'
  exact hQ ext' m' (LegacyBridge.m6HdrExtInitOk_iff ext' |>.mp hi' |>.1) hi' trivial hm'

private theorem legacyEnsureWmCall {Γ : Env}
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" m6ExtEnsureInitSpec) :
    EnsureWmOnWithCall false Γ LegacyWmOk (fun _ _ _ => True) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, Rwm, hext, _, hok, hm, hQ⟩
  rcases hok rfl with ⟨c, s, R, rfl, rfl, hcfg, hlen, rfl⟩
  rw [← hdr_ext_to_wmMem_false, ← fullM6HdrMem_hdr_ext64] at hm
  refine hEnsure (c.hdr, ()) m Q X
    (m6ExtEnsureInitSpec_of hcfg (extOk_to_legacy hext) hlen hm ?_)
  intro ext' m' hi' heq hm'
  rw [fullM6HdrMem_hdr_ext64, hdr_ext_to_wmMem_false] at hm'
  exact hQ ext' m' (LegacyBridge.m6HdrExtInitOk_iff ext' |>.mp hi' |>.1) hi' heq trivial hm'

private theorem legacyEnsureWith {Γ : Env}
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" m6ExtEnsureInitSpec)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (hOk : ∀ hp h Rfull, Ok hp h Rfull →
      ∃ c s R, hp = c.hdr ∧ FullM6HdrCfgOk c ∧ FullState.LengthsOk c s ∧
        h = LegacyBridge.toFullHdr c s ∧ Rfull = (LegacyBridge.FullArrs c s ⋆ R)) :
    EnsureWithCall Γ Ok (fun _ _ _ => True) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, Rfull, hgeom, hok, hm, hQ⟩
  rcases hOk hp h Rfull hok with ⟨c, s, R, rfl, hcfg, hlen, rfl, rfl⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm
  refine hEnsure (c.hdr, ()) m Q X
    (m6ExtEnsureInitSpec_of hcfg (extOk_to_legacy hgeom.len) hlen hm ?_)
  intro ext' m' hi' heq hm'
  rw [fullM6HdrMem_hdr_ext64] at hm'
  have hext' : M6ExtOk ext' := (LegacyBridge.m6HdrExtInitOk_iff ext').mp hi' |>.1
  exact hQ ext' m' ⟨hgeom.cfg, hext'⟩ hi' heq trivial hm'

private theorem legacySingleEnsure {Γ : Env}
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" m6ExtEnsureInitSpec)
    (c : FullCfg) (s : FullState) (R : Mem 64 → Prop)
    (hcfg : FullM6HdrCfgOk c) (hlen : FullState.LengthsOk c s) :
    EnsureWithCall Γ (SingleOk c s R) (fun _ _ _ => True) :=
  legacyEnsureWith hEnsure _ fun _ _ _ hok => ⟨c, s, R, hok.1, hcfg, hlen, hok.2.1, hok.2.2⟩

private theorem legacyFixedEnsure {Γ : Env}
    (hEnsure : Γ.Has "kissat_tiers_ensure_init" m6ExtEnsureInitSpec)
    (c : FullCfg) (s₀ : FullState) (R : Mem 64 → Prop) (hcfg : FullM6HdrCfgOk c) :
    EnsureWithCall Γ (FixedOk c s₀ R) (fun _ _ _ => True) :=
  legacyEnsureWith hEnsure _ fun _ _ _ hok => by
    rcases hok with ⟨hhp, s, _, hlen, _, hh, hr⟩
    exact ⟨c, s, R, hhp, hcfg, hlen, hh, hr⟩

private theorem legacySyncCall {Γ : Env}
    (hSync : Γ.Has "kissat_sync_tier_limits" (m6HdrW2aSpec [] []))
    (c : FullCfg) (s₀ : FullState) (R : Mem 64 → Prop) (hcfg : FullM6HdrCfgOk c) :
    SyncCall Γ Proof.Spec.M6ExtW2bPres (FixedOk c s₀ R) (FixedUpd c s₀ R) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, Rfull, hgeom, hi, ⟨rfl, s, hcore, hlen, hpres, rfl, rfl⟩, hm, hQ⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm
  refine hSync (c.hdr, ()) m Q X
    (m6HdrW2aSpec_of rfl hcfg (extOk_to_legacy hgeom.len) hlen hm ?_)
  intro ⟨⟩ ext' s' m' hcore' hlen' hpres' hext' himpl hm'
  rw [fullM6HdrMem_hdr_ext64] at hm'
  rcases himpl hi with ⟨hi', hw2b⟩
  have hupd : FixedUpd c s₀ R (LegacyBridge.toFullHdr c s) (LegacyBridge.FullArrs c s ⋆ R)
      (LegacyBridge.toFullHdr c s') (LegacyBridge.FullArrs c s' ⋆ R) :=
    Or.inr fun _ => ⟨rfl, s', hcore'.trans hcore, hlen', scratchPres_trans hpres hpres', rfl, rfl⟩
  exact hQ (LegacyBridge.toFullHdr c s') (LegacyBridge.FullArrs c s' ⋆ R) ext' m'
    hupd ⟨hgeom.cfg, extOk_of_legacy hext'⟩ hi' hw2b hm'

private theorem legacyComputeModeCall {Γ : Env}
    (hMode : Γ.Has "kissat_compute_tier_limits_mode" (m6HdrW2aSpec [i64] []))
    (c : FullCfg) (s₀ : FullState) (R : Mem 64 → Prop) (hcfg : FullM6HdrCfgOk c) :
    ComputeModeCall Γ (fun ext ext' => M6ExtInitOk ext → M6ExtInitOk ext')
      Proof.Spec.M6ExtW2bPres (FixedOk c s₀ R) (FixedUpd c s₀ R) := by
  rintro ⟨hp, st, ⟨⟩⟩ m Q X ⟨h, ext, Rfull, hgeom, ⟨rfl, s, hcore, hlen, hpres, rfl, rfl⟩, hm, hQ⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm
  refine hMode (c.hdr, st, ()) m Q X
    (m6HdrW2aSpec_of rfl hcfg (extOk_to_legacy hgeom.len) hlen hm ?_)
  intro ⟨⟩ ext' s' m' hcore' hlen' hpres' hext' himpl hm'
  rw [fullM6HdrMem_hdr_ext64] at hm'
  have hupd : FixedUpd c s₀ R (LegacyBridge.toFullHdr c s) (LegacyBridge.FullArrs c s ⋆ R)
      (LegacyBridge.toFullHdr c s') (LegacyBridge.FullArrs c s' ⋆ R) :=
    Or.inr fun _ => ⟨rfl, s', hcore'.trans hcore, hlen', scratchPres_trans hpres hpres', rfl, rfl⟩
  exact hQ (LegacyBridge.toFullHdr c s') (LegacyBridge.FullArrs c s' ⋆ R) ext' m'
    hupd ⟨hgeom.cfg, extOk_of_legacy hext'⟩ (fun hi => (himpl hi).1) (fun hi => (himpl hi).2) hm'

private theorem legacyComputeSetCall {Γ : Env}
    (hComp : Γ.Has "kissat_compute_and_set_tier_limits" (m6HdrW2aSpec [] []))
    (c : FullCfg) (s₀ : FullState) (R : Mem 64 → Prop) (hcfg : FullM6HdrCfgOk c) :
    ComputeSetCall Γ (fun ext ext' => M6ExtInitOk ext → M6ExtInitOk ext')
      Proof.Spec.M6ExtW2bPres (FixedOk c s₀ R) (FixedUpd c s₀ R) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, Rfull, hgeom, ⟨rfl, s, hcore, hlen, hpres, rfl, rfl⟩, hm, hQ⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm
  refine hComp (c.hdr, ()) m Q X
    (m6HdrW2aSpec_of rfl hcfg (extOk_to_legacy hgeom.len) hlen hm ?_)
  intro ⟨⟩ ext' s' m' hcore' hlen' hpres' hext' himpl hm'
  rw [fullM6HdrMem_hdr_ext64] at hm'
  have hupd : FixedUpd c s₀ R (LegacyBridge.toFullHdr c s) (LegacyBridge.FullArrs c s ⋆ R)
      (LegacyBridge.toFullHdr c s') (LegacyBridge.FullArrs c s' ⋆ R) :=
    Or.inr fun _ => ⟨rfl, s', hcore'.trans hcore, hlen', scratchPres_trans hpres hpres', rfl, rfl⟩
  exact hQ (LegacyBridge.toFullHdr c s') (LegacyBridge.FullArrs c s' ⋆ R) ext' m'
    hupd ⟨hgeom.cfg, extOk_of_legacy hext'⟩ (fun hi => (himpl hi).1) (fun hi => (himpl hi).2) hm'

private theorem legacyDrInitCall {Γ : Env}
    (hDr : Γ.Has "kissat_decision_rate_init" m6HdrDrMutSpec)
    (c : FullCfg) (s : FullState) (R : Mem 64 → Prop)
    (hcfg : FullM6HdrCfgOk c) (hlen : FullState.LengthsOk c s) :
    DrInitCall Γ Proof.Spec.M6ExtW2aPres (SingleOk c s R) Eq := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, Rfull, hgeom, ⟨rfl, rfl, rfl⟩, hm, hQ⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm
  refine hDr (c.hdr, ()) m Q X (m6HdrDrMutSpec_of hcfg (extOk_to_legacy hgeom.len) hlen hm ?_)
  intro ext' m' hi' hw2a hm'
  rw [fullM6HdrMem_hdr_ext64] at hm'
  have hext' : M6ExtOk ext' := (LegacyBridge.m6HdrExtInitOk_iff ext').mp hi' |>.1
  exact hQ (LegacyBridge.toFullHdr c s) ext' m' rfl ⟨hgeom.cfg, hext'⟩ hi' hw2a hm'

private theorem init_impl (Γ : Env) :
    SpecEntry.Impl Γ Src.Tiers.kissat_tiers_init
      (SpecEntry.ofFn Src.Tiers.kissat_tiers_init m6HdrInitSpec) := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  rcases hpre with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64, hdr_ext_to_wmMem_false] at hm
  refine kissat_tiers_init_wp_gen Γ (Ok := LegacyWmOk) (c.hdr, ()) m Q X
    ⟨(LegacyBridge.toFullHdr c s).switched, ext, _, extOk_of_legacy hext,
      ⟨c, s, R, rfl, rfl, hcfg, hlen, rfl⟩, hm, fun m' hm' => ?_⟩
  rw [← hdr_ext_to_wmMem_false, ← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ _ m' (m6InitExt_initOk _) hm'

private theorem ensure_init_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_tiers_ensure_init
      (SpecEntry.ofFn Src.Tiers.kissat_tiers_ensure_init m6ExtEnsureInitSpec) := by
  have hInit := Proof.Tiers.Spec.has_kissat_tiers_init hTiers
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  rcases hpre with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64, hdr_ext_to_wmMem_false] at hm
  refine kissat_tiers_ensure_init_wp_gen Γ (legacyInitCall hInit) false c.hdr
    (LegacyBridge.toFullHdr c s).switched ext _ (extOk_of_legacy hext)
    (fun hfalse => Bool.noConfusion hfalse)
    (fun _ => ⟨c, s, R, rfl, rfl, hcfg, hlen, rfl⟩) m Q X hm fun ext' m' _ hi' heq' _ hm' => ?_
  rw [← hdr_ext_to_wmMem_false, ← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ ext' m' hi' heq' hm'

private theorem add_ticks_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_add_ticks
      (SpecEntry.ofFn Src.Tiers.kissat_add_ticks Proof.Tiers.Spec.m6HdrAddTicksSpec) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ticks, ⟨⟩⟩
  rcases hpre with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_add_ticks_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen)
    c.hdr ticks (LegacyBridge.toFullHdr c s) ext _
    (LegacyBridge.m6Geom_of_legacy hcfg hext) ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext1 m' hgeom1 hi1 heq1 _ hm'
  let st' := if s.core.probing ≠ 0#64 then s.scratch.search_ticks
    else s.scratch.search_ticks + ticks
  let s' : FullState := { s with scratch := { s.scratch with search_ticks := st' } }
  let idx := addTicksIdx (LegacyBridge.toFullHdr c s).probing (LegacyBridge.toFullHdr c s).stable
  let ext' := ext1.set idx (ext1.getD idx 0#64 + ticks)
  have hhdr : addTicksHdr (LegacyBridge.toFullHdr c s) ticks = LegacyBridge.toFullHdr c s' := by
    by_cases hp0 : s.core.probing ≠ 0#64 <;>
      simp [addTicksHdr, st', s', hp0, LegacyBridge.toFullHdr, FullHdr.set_search_ticks]
  have harr : LegacyBridge.FullArrs c s = LegacyBridge.FullArrs c s' := rfl
  rw [hhdr, harr, show ext1.set idx (ext1.getD idx 0#64 + ticks) = ext' from rfl,
    ← fullM6HdrMem_hdr_ext64 (c := c) (ext := ext') (s := s') (R := R)] at hm'
  have hge : 24 ≤ idx := by simp [idx, addTicksIdx, m6WWmBase]
  have hpres : M6HdrScratchPres s s' :=
    ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have hlen' : ext'.length = 288 := by simp [ext', hgeom1.len]
  refine hQ ext' s' m' rfl
    (scratchLengthsOk_with_tiers_ticks hlen s.scratch.tier1 s.scratch.tier2 st')
    hpres rfl rfl (M6HdrExtOk.of_len hlen') (fun hi => ?_) hm'
  rcases (LegacyBridge.m6HdrExtInitOk_iff ext1).mp hi1 with ⟨hlen1, h0⟩
  refine ⟨(LegacyBridge.m6HdrExtInitOk_iff ext').mpr ⟨hlen', ?_⟩, ?_⟩
  · dsimp only [ext']; rw [List.getElem?_set_ne (by omega)]; exact h0
  · dsimp only [ext']; rw [heq1 hi]; exact Proof.Spec.M6ExtW2bPres.set_ge8 _ (by omega)

private theorem sync_tier_limits_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_sync_tier_limits
      (SpecEntry.ofFn Src.Tiers.kissat_sync_tier_limits (m6HdrW2aSpec [] []) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_sync_tier_limits_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen)
    c.hdr (LegacyBridge.toFullHdr c s) ext _
    (LegacyBridge.m6Geom_of_legacy hcfg hext) ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext1 m' hgeom1 hi1 heq1 _ hm'
  let t1 := ext1.getD m6WTier1 0#64
  let t2 := ext1.getD (m6WTier2 + 1) 0#64
  let t2' := if t2 < t1 then t1 else t2
  let s' : FullState := { s with scratch := { s.scratch with tier1 := t1, tier2 := t2' } }
  have hpres : M6HdrScratchPres s s' :=
    ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have harr : LegacyBridge.FullArrs c s = LegacyBridge.FullArrs c s' := rfl
  rw [show syncTierHdrOf (LegacyBridge.toFullHdr c s) ext1 = LegacyBridge.toFullHdr c s' from rfl,
    harr, ← fullM6HdrMem_hdr_ext64 (c := c) (ext := ext1) (s := s') (R := R)] at hm'
  exact hQ () ext1 s' m' rfl
    (scratchLengthsOk_with_tiers_ticks hlen t1 t2' s.scratch.search_ticks)
    hpres (extOk_to_legacy hgeom1.len)
    (fun hi => ⟨hi1, by rw [heq1 hi]; exact Proof.Spec.M6ExtW2bPres.refl ext⟩) hm'

private theorem compute_mode_impl (Γ : Env) (hDeps : Γ.Sat Proof.Float64.Spec.specs)
    (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_compute_tier_limits_mode
      (SpecEntry.ofFn Src.Tiers.kissat_compute_tier_limits_mode (m6HdrW2aSpec [i64] []) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  have hSync := Proof.Tiers.Spec.has_kissat_sync_tier_limits hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, st, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_compute_tier_limits_mode_wp_gen Γ (legacyFixedEnsure hEnsure c s R hcfg)
    (legacySyncCall hSync c s R hcfg) (f64u_from_has hDeps) (f64u_mul_has hDeps) (f64u_to_has hDeps)
    legacyW2bLaws c.hdr st (LegacyBridge.toFullHdr c s) ext _
    (LegacyBridge.m6Geom_of_legacy hcfg hext) (fixedOk_self hlen) m Q X hm ?_
  intro h' R' ext' m' hupd hgeom' hi' hw2b hm'
  have hok' : FixedOk c s R c.hdr h' R' := by
    rcases hupd with ⟨rfl, rfl⟩ | f
    · exact fixedOk_self hlen
    · exact f (fixedOk_self hlen)
  rcases hok' with ⟨_, s', hcore', hlen', hpres', rfl, rfl⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ () ext' s' m' hcore' hlen' hpres' (extOk_to_legacy hgeom'.len)
    (fun hi => ⟨hi', hw2b hi⟩) hm'

private theorem compute_and_set_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_compute_and_set_tier_limits
      (SpecEntry.ofFn Src.Tiers.kissat_compute_and_set_tier_limits (m6HdrW2aSpec [] []) true) := by
  have hMode := Proof.Tiers.Spec.has_kissat_compute_tier_limits_mode hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_compute_and_set_tier_limits_wp_gen Γ (legacyComputeModeCall hMode c s R hcfg)
    c.hdr (LegacyBridge.toFullHdr c s) ext _ (LegacyBridge.m6Geom_of_legacy hcfg hext)
    (fixedOk_self hlen) m Q X hm ?_
  intro h' R' ext' m' hupd hgeom' hinit' hw2b hm'
  have hok' : FixedOk c s R c.hdr h' R' := by
    rcases hupd with ⟨rfl, rfl⟩ | f
    · exact fixedOk_self hlen
    · exact f (fixedOk_self hlen)
  rcases hok' with ⟨_, s', hcore', hlen', hpres', rfl, rfl⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ () ext' s' m' hcore' hlen' hpres' (extOk_to_legacy hgeom'.len)
    (fun hi => ⟨hinit' hi, hw2b hi⟩) hm'

private theorem update_tier_limits_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_update_tier_limits
      (SpecEntry.ofFn Src.Tiers.kissat_update_tier_limits (m6HdrW2aSpec [] []) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  have hComp := Proof.Tiers.Spec.has_kissat_compute_and_set_tier_limits hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_update_tier_limits_wp_gen Γ (legacyFixedEnsure hEnsure c s R hcfg)
    (legacyComputeSetCall hComp c s R hcfg) (fixedUpd_refl c s R) legacyW2bLaws
    (fun _ _ hi₁ himp => himp hi₁)
    c.hdr (LegacyBridge.toFullHdr c s) ext _ (LegacyBridge.m6Geom_of_legacy hcfg hext)
    (fixedOk_self hlen) m Q X hm ?_
  intro h' R' ext' m' hupd hgeom' hi' hw2b hm'
  have hok' : FixedOk c s R c.hdr h' R' := by
    rcases hupd with ⟨rfl, rfl⟩ | f
    · exact fixedOk_self hlen
    · exact f (fixedOk_self hlen)
  rcases hok' with ⟨_, s', hcore', hlen', hpres', rfl, rfl⟩
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ () ext' s' m' hcore' hlen' hpres' (extOk_to_legacy hgeom'.len)
    (fun hi => ⟨hi', hw2b hi⟩) hm'

private theorem record_glue_used_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_record_glue_used
      (SpecEntry.ofFn Src.Tiers.kissat_record_glue_used (m6HdrW2aSpec [i64] []) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, glue, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_record_glue_used_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen)
    legacyW2bLaws c.hdr glue (LegacyBridge.toFullHdr c s) ext _
    (LegacyBridge.m6Geom_of_legacy hcfg hext) ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext' m' hgeom' hi' hw2b hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ () ext' s m' rfl hlen (M6HdrScratchPres.refl s) (extOk_to_legacy hgeom'.len)
    (fun hi => ⟨hi', hw2b hi⟩) hm'

private theorem get_tier1_limit_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_get_tier1_limit
      (SpecEntry.ofFn Src.Tiers.kissat_get_tier1_limit (m6HdrW2aSpec [Ty.bool] [i64]) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, viv, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_get_tier1_limit_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen)
    c.hdr viv (LegacyBridge.toFullHdr c s) ext _ (LegacyBridge.m6Geom_of_legacy hcfg hext)
    ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext1 m' hgeom1 hi1 heq1 _ hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ (_, ()) ext1 s m' rfl hlen (M6HdrScratchPres.refl s) (extOk_to_legacy hgeom1.len)
    (fun hi => ⟨hi1, by rw [heq1 hi]; exact Proof.Spec.M6ExtW2bPres.refl ext⟩) hm'

private theorem get_tier2_limit_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_get_tier2_limit
      (SpecEntry.ofFn Src.Tiers.kissat_get_tier2_limit (m6HdrW2aSpec [Ty.bool] [i64]) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, viv, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_get_tier2_limit_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen)
    c.hdr viv (LegacyBridge.toFullHdr c s) ext _ (LegacyBridge.m6Geom_of_legacy hcfg hext)
    ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext1 m' hgeom1 hi1 heq1 _ hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ (_, ()) ext1 s m' rfl hlen (M6HdrScratchPres.refl s) (extOk_to_legacy hgeom1.len)
    (fun hi => ⟨hi1, by rw [heq1 hi]; exact Proof.Spec.M6ExtW2bPres.refl ext⟩) hm'

private theorem delaying_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_delaying
      (SpecEntry.ofFn Src.Tiers.kissat_delaying (m6HdrW2aSpec [i64] [Ty.bool]) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, id, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_delaying_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen) legacyW2bLaws
    c.hdr id (LegacyBridge.toFullHdr c s) ext _ (LegacyBridge.m6Geom_of_legacy hcfg hext)
    ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro r ext' m' hgeom' himpl hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ (r, ()) ext' s m' rfl hlen (M6HdrScratchPres.refl s)
    (extOk_to_legacy hgeom'.len) himpl hm'

private theorem bump_delay_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_bump_delay
      (SpecEntry.ofFn Src.Tiers.kissat_bump_delay (m6HdrW2aSpec [i64] []) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, id, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_bump_delay_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen) legacyW2bLaws
    c.hdr id (LegacyBridge.toFullHdr c s) ext _ (LegacyBridge.m6Geom_of_legacy hcfg hext)
    ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext' m' hgeom' himpl hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ () ext' s m' rfl hlen (M6HdrScratchPres.refl s) (extOk_to_legacy hgeom'.len) himpl hm'

private theorem reduce_delay_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_reduce_delay
      (SpecEntry.ofFn Src.Tiers.kissat_reduce_delay (m6HdrW2aSpec [i64] []) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, id, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_reduce_delay_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen) legacyW2bLaws
    c.hdr id (LegacyBridge.toFullHdr c s) ext _ (LegacyBridge.m6Geom_of_legacy hcfg hext)
    ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext' m' hgeom' himpl hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ () ext' s m' rfl hlen (M6HdrScratchPres.refl s) (extOk_to_legacy hgeom'.len) himpl hm'

private theorem get_watermark_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_get_watermark
      (SpecEntry.ofFn Src.Tiers.kissat_get_watermark Proof.Tiers.Spec.m6HdrGetWatermarkSpec) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, kind, ⟨⟩⟩
  rcases hpre with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  by_cases hk : kind.toNat < 8
  · rw [fullM6HdrMem_hdr_ext64, hdr_ext_to_wmMem_false] at hm
    refine wmGetSpec_wp_on_gen Γ false (legacyEnsureWmCall hEnsure) c.hdr kind
      (LegacyBridge.toFullHdr c s).switched ext _ hk (extOk_of_legacy hext)
      (fun hfalse => Bool.noConfusion hfalse)
      (fun _ => ⟨c, s, R, rfl, rfl, hcfg, hlen, rfl⟩) m Q hm ?_ X
    intro r ext' m' hext' hi' heq' _ _ hm'
    rw [← hdr_ext_to_wmMem_false, ← fullM6HdrMem_hdr_ext64] at hm'
    exact hQ r ext' s m' rfl hlen (M6HdrScratchPres.refl s) rfl (extOk_to_legacy hext')
      (fun hi => ⟨hi', by rw [heq' hi]; exact Proof.Spec.M6ExtW2bPres.refl ext⟩) hm'
  · refine kissat_get_watermark_oob_wp Γ c.hdr kind hk m Q X ?_
    exact hQ 0#64 ext s m rfl hlen (M6HdrScratchPres.refl s) rfl hext
      (fun hi => ⟨hi, Proof.Spec.M6ExtW2bPres.refl ext⟩) hm

private theorem set_watermark_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_set_watermark
      (SpecEntry.ofFn Src.Tiers.kissat_set_watermark (m6HdrW2aSpec [i64, i64] []) true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun args m Q X hw2 => ?_
  rcases args with ⟨hp, kind, val, ⟨⟩⟩
  rcases m6HdrW2aSpec_elim hw2 with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  by_cases hk : kind.toNat < 8
  · rw [fullM6HdrMem_hdr_ext64, hdr_ext_to_wmMem_false] at hm
    refine wmSetSpec_wp_on_gen Γ false (legacyEnsureWmCall hEnsure) c.hdr kind val
      (LegacyBridge.toFullHdr c s).switched ext _ hk (extOk_of_legacy hext)
      (fun hfalse => Bool.noConfusion hfalse)
      (fun _ => ⟨c, s, R, rfl, rfl, hcfg, hlen, rfl⟩) m Q hm ?_ X
    intro ext1 m' hext1 hi1 heq1 _ hm'
    rw [← hdr_ext_to_wmMem_false, ← fullM6HdrMem_hdr_ext64] at hm'
    let ext' := ext1.set (m6WWmBase + kind.toNat) val
    have hlen' : ext'.length = 288 := by dsimp only [ext']; rw [List.length_set]; exact hext1
    refine hQ () ext' s m' rfl hlen (M6HdrScratchPres.refl s)
      (M6HdrExtOk.of_len hlen') (fun hi => ?_) hm'
    rcases (LegacyBridge.m6HdrExtInitOk_iff ext1).mp hi1 with ⟨hlen1, h0⟩
    refine ⟨(LegacyBridge.m6HdrExtInitOk_iff ext').mpr ⟨hlen', ?_⟩, ?_⟩
    · dsimp only [ext']; rw [List.getElem?_set_ne (by simp [m6WWmBase])]; exact h0
    · dsimp only [ext']; rw [heq1 hi]
      exact Proof.Spec.M6ExtW2bPres.set_ge8 val (by simp [m6WWmBase]; omega)
  · refine kissat_set_watermark_oob_wp Γ c.hdr kind val hk m Q X ?_
    exact hQ () ext s m rfl hlen (M6HdrScratchPres.refl s) hext
      (fun hi => ⟨hi, Proof.Spec.M6ExtW2bPres.refl ext⟩) hm

private theorem decision_rate_init_impl (Γ : Env) (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_decision_rate_init
      (SpecEntry.ofFn Src.Tiers.kissat_decision_rate_init m6HdrDrMutSpec true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  rcases m6HdrDrMutSpec_elim hpre with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_decision_rate_init_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen)
    (fun _ => rfl) legacyW2aLaws c.hdr (LegacyBridge.toFullHdr c s) ext _
    (LegacyBridge.m6Geom_of_legacy hcfg hext) ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  rintro _ ext' m' rfl _ hi' hw2a hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ ext' m' hi' hw2a hm'

private theorem decision_rate_update_impl (Γ : Env) (hDeps : Γ.Sat Proof.Float64.Spec.specs)
    (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_decision_rate_update
      (SpecEntry.ofFn Src.Tiers.kissat_decision_rate_update m6HdrDrMutSpec true) := by
  have hDr := Proof.Tiers.Spec.has_kissat_decision_rate_init hTiers
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  rcases m6HdrDrMutSpec_elim hpre with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_decision_rate_update_wp_gen Γ (legacyDrInitCall hDr c s R hcfg hlen)
    (f64u_from_has hDeps) (f64u_sub_has hDeps) (f64u_mul_has hDeps) (f64u_add_has hDeps)
    legacyW2aLaws c.hdr (LegacyBridge.toFullHdr c s) ext _
    (LegacyBridge.m6Geom_of_legacy hcfg hext) ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro ext' m' _ hi' hw2a hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ ext' m' hi' hw2a hm'

private theorem decision_rate_allow_impl (Γ : Env) (hDeps : Γ.Sat Proof.Float64.Spec.specs)
    (hTiers : Γ.Sat Proof.Tiers.Spec.specs) :
    SpecEntry.Impl Γ Src.Tiers.kissat_decision_rate_allow
      (SpecEntry.ofFn Src.Tiers.kissat_decision_rate_allow m6HdrDrAllowSpec true) := by
  have hEnsure := Proof.Tiers.Spec.has_kissat_tiers_ensure_init hTiers
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  rcases m6HdrDrAllowSpec_elim hpre with ⟨c, ext, s, R, rfl, hcfg, hext, hlen, hm, hQ⟩
  rw [fullM6HdrMem_hdr_ext64] at hm
  refine kissat_decision_rate_allow_wp_gen Γ (legacySingleEnsure hEnsure c s R hcfg hlen)
    (f64u_sub_has hDeps) (f64u_div_has hDeps) c.hdr (LegacyBridge.toFullHdr c s) ext _
    (LegacyBridge.m6Geom_of_legacy hcfg hext) ⟨rfl, rfl, rfl⟩ m Q X hm ?_
  intro r ext' m' _ hi' heq hm'
  rw [← fullM6HdrMem_hdr_ext64] at hm'
  exact hQ r ext' m' hi' heq hm'

private theorem impl_ofFn_cast {Γ : Env} {fn : Fn} {as' rs' : List Ty}
    {spec : Spec as' rs'} (ha : as' = fn.as) (hr : rs' = fn.rs)
    (h : SpecEntry.Impl Γ fn (SpecEntry.ofFn fn (ha ▸ hr ▸ spec) true)) :
    SpecEntry.Impl Γ fn ⟨fn.name, as', rs', spec, true⟩ := by
  subst ha; subst hr; exact h

public theorem cert : SegCert Proof.Float64.Spec.specs Src.Tiers.fns Proof.Tiers.Spec.specs := by
  intro Γ hDeps hTiers
  exact ⟨init_impl Γ, ensure_init_impl Γ hTiers, add_ticks_impl Γ hTiers,
    impl_ofFn_cast rfl rfl (sync_tier_limits_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (compute_mode_impl Γ hDeps hTiers),
    impl_ofFn_cast rfl rfl (compute_and_set_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (update_tier_limits_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (record_glue_used_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (get_tier1_limit_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (get_tier2_limit_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (delaying_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (bump_delay_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (reduce_delay_impl Γ hTiers),
    get_watermark_impl Γ hTiers,
    impl_ofFn_cast rfl rfl (set_watermark_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (decision_rate_init_impl Γ hTiers),
    impl_ofFn_cast rfl rfl (decision_rate_update_impl Γ hDeps hTiers),
    impl_ofFn_cast rfl rfl (decision_rate_allow_impl Γ hDeps hTiers),
    trivial⟩

end LeanQbe.T.Examples.Kissat.Proof.Tiers.Shim
