/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Shared State Bundles & FrameCalc Call Wrappers for `kissat_probe` (`Proofs.Probe.Calls`)

Provides:
1. `ProbeSpState`, `ProbeDnState`, and `ProbePost` bundling `M6Geom`, `CfgEq`, `ProbeHdrBounds`,
   `ArrLensOk h probeArrs vs`, `ProbeSparseInv`/`ProbeDenseInv`, and `fuel` monotonicity.
2. View/array update helpers (`probeSpState_of_view`, `probeDnState_of_view`,
   `probeDnState_set_glueUsed`, `probeDenseInv_inconsistent_unsat`).
3. Uniform `wp_probe_*` call adapters over `ProbeMem hp h ext vs ⋆ F hp h ⋆ R` for all `Tiers`,
   `Dense`, `Forward`, `Transitive`, and `ProbeFramedDeps` callees.

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. State Bundles, Exit Postcondition & Metadata Updates -/

/-- Full sparse-mode probing state invariant along `kissat_probe`. -/
public structure ProbeSpState (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  cfg : h0.CfgEq h
  bounds : ProbeHdrBounds h
  lens : ArrLensOk h probeArrs vs
  inv : ProbeSparseInv F0 h vs
  fuel : h.fuel.toNat ≤ h0.fuel.toNat

/-- Full dense-mode probing state invariant along `kissat_probe`. -/
public structure ProbeDnState (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  cfg : h0.CfgEq h
  bounds : ProbeHdrBounds h
  lens : ArrLensOk h probeArrs vs
  inv : ProbeDenseInv F0 h vs
  fuel : h.fuel.toNat ≤ h0.fuel.toNat

/-- Top-level postcondition required by `probeSpecWith F`. -/
@[expose] public def ProbePost (F : ProbeExtraFrame) (F0 : CNF Nat) (hp : BitVec 64)
    (h0 : FullHdr) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    M6Geom hp ext' → h0.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
    h'.fuel.toNat ≤ h0.fuel.toNat → (r = 1#64 ∨ r = 20#64) →
    (r = 20#64 → F0.Unsat) → (r = 1#64 → ProbeSparseInv F0 h' vs') →
    (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

public theorem probeDenseInv_inconsistent_unsat {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (hdn : ProbeDenseInv F0 h vs) (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  let ⟨_, hw⟩ := hdn
  hw.witness.ext_sound.2 (hw.witness.inconsistent_sound hinc)

public theorem denseHdrFrame_set_probing (h : FullHdr) (v : BitVec 64) :
    DenseHdrFrame h (h.set_probing v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem denseHdrFrame_set_probings (h : FullHdr) (v : BitVec 64) :
    DenseHdrFrame h (h.set_probings v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem denseHdrFrame_set_probe_limit (h : FullHdr) (v : BitVec 64) :
    DenseHdrFrame h (h.set_probe_limit v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem probeSpState_of_view {F0 : CNF Nat} {hp : BitVec 64} {h0 h h' : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals}
    (hv : probeView h' = probeView h) (hcfg : h.CfgEq h') (hfu : h'.fuel = h.fuel)
    (hs : ProbeSpState F0 hp h0 h ext vs) : ProbeSpState F0 hp h0 h' ext vs :=
  { m6 := hs.m6
    cfg := hs.cfg.trans hcfg
    bounds := probeHdrBounds_of_view hv hs.bounds
    lens := fun a ha => by rw [expectedArrLen_congr_hdr hcfg a]; exact hs.lens a ha
    inv := probeSparseInv_of_view hv hs.inv
    fuel := hfu ▸ hs.fuel }

public theorem probeDnState_of_view {F0 : CNF Nat} {hp : BitVec 64} {h0 h h' : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals}
    (hv : probeView h' = probeView h) (hcfg : h.CfgEq h') (hfu : h'.fuel = h.fuel)
    (hs : ProbeDnState F0 hp h0 h ext vs) : ProbeDnState F0 hp h0 h' ext vs :=
  { m6 := hs.m6
    cfg := hs.cfg.trans hcfg
    bounds := probeHdrBounds_of_view hv hs.bounds
    lens := fun a ha => by rw [expectedArrLen_congr_hdr hcfg a]; exact hs.lens a ha
    inv := probeDenseInv_of_view hv hs.inv
    fuel := hfu ▸ hs.fuel }

public theorem probeSparseInv_of_core {F0 : CNF Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hv : probeView h' = probeView h) (hc : ProbeCoreArrsEq vs vs')
    (hs : ProbeSparseInv F0 h vs) : ProbeSparseInv F0 h' vs' := by
  rcases hs with ⟨F_cur, hw⟩
  rcases hc with ⟨hval, hlm, hmrk, _, hlvl, hrsn, htrl, htp, _, _, hft, _, hwv, _, har, hwst,
    hll, _, hgu⟩
  refine ⟨F_cur,
    { witness := coreWitnessInv_congr_vals hval hlvl hrsn htrl htp hft hwv har hwst
        (coreWitnessInv_of_view hv hw.witness)
      watch_ok := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        have hcv : h'.cur_vars = h.cur_vars := congrArg ProbeCoreView.cur_vars hv
        have hdm : h'.dense_mode = h.dense_mode := congrArg ProbeCoreView.dense_mode hv
        have hoom : h'.oom = h.oom := congrArg ProbeCoreView.oom hv
        exact fun hoom' =>
          denseWatchLargeOk_congr (hw.watch_ok (hoom ▸ hoom')) hdm hcv hal hoom har hwv hwst
      cur_level_zero := by
        have hcl : h'.cur_level = h.cur_level := congrArg ProbeCoreView.cur_level hv
        rw [hcl]; exact hw.cur_level_zero
      marks_clear := by
        have hmv : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
        exact ⟨fun v hvlt => by rw [hmrk]; exact hw.marks_clear.1 v (hmv ▸ hvlt),
               fun l hllt => by rw [hlm]; exact hw.marks_clear.2 l (hmv ▸ hllt)⟩
      arena_nodup := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        rw [hal, har]; exact hw.arena_nodup
      last_learned := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        rw [hal, har, hll]; exact hw.last_learned
      first_red_ok := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        have hfr : h'.first_reducible = h.first_reducible :=
          congrArg ProbeCoreView.first_reducible hv
        rw [FirstReducibleOk, hal, hfr, har]; exact hw.first_red_ok
      swp_sched_len_le := by
        have hmv : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
        rw [hgu, hmv]; exact hw.swp_sched_len_le
      dense_zero := by
        have hdm : h'.dense_mode = h.dense_mode := congrArg ProbeCoreView.dense_mode hv
        rw [hdm]; exact hw.dense_zero }⟩

public theorem probeDenseInv_of_core {F0 : CNF Nat} {h h' : FullHdr} {vs vs' : ArrVals}
    (hv : probeView h' = probeView h) (hc : ProbeCoreArrsEq vs vs')
    (hs : ProbeDenseInv F0 h vs) : ProbeDenseInv F0 h' vs' := by
  rcases hs with ⟨F_cur, hw⟩
  rcases hc with ⟨hval, hlm, hmrk, _, hlvl, hrsn, htrl, htp, _, _, hft, _, hwv, _, har, hwst,
    hll, _, hgu⟩
  refine ⟨F_cur,
    { witness := coreWitnessInv_congr_vals hval hlvl hrsn htrl htp hft hwv har hwst
        (coreWitnessInv_of_view hv hw.witness)
      watch_ok := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        have hcv : h'.cur_vars = h.cur_vars := congrArg ProbeCoreView.cur_vars hv
        have hdm : h'.dense_mode = h.dense_mode := congrArg ProbeCoreView.dense_mode hv
        have hoom : h'.oom = h.oom := congrArg ProbeCoreView.oom hv
        exact denseWatchLargeOk_congr hw.watch_ok hdm hcv hal hoom har hwv hwst
      cur_level_zero := by
        have hcl : h'.cur_level = h.cur_level := congrArg ProbeCoreView.cur_level hv
        rw [hcl]; exact hw.cur_level_zero
      marks_clear := by
        have hmv : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
        exact ⟨fun v hvlt => by rw [hmrk]; exact hw.marks_clear.1 v (hmv ▸ hvlt),
               fun l hllt => by rw [hlm]; exact hw.marks_clear.2 l (hmv ▸ hllt)⟩
      arena_nodup := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        rw [hal, har]; exact hw.arena_nodup
      last_learned := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        rw [hal, har, hll]; exact hw.last_learned
      first_red_ok := by
        have hal : h'.arena_len = h.arena_len := congrArg ProbeCoreView.arena_len hv
        have hfr : h'.first_reducible = h.first_reducible :=
          congrArg ProbeCoreView.first_reducible hv
        rw [FirstReducibleOk, hal, hfr, har]; exact hw.first_red_ok
      swp_sched_len_le := by
        have hmv : h'.max_vars = h.max_vars := congrArg (fun v => v.cfg.max_vars) hv
        rw [hgu, hmv]; exact hw.swp_sched_len_le
      dense_nz := by
        have hdm : h'.dense_mode = h.dense_mode := congrArg ProbeCoreView.dense_mode hv
        rw [hdm]; exact hw.dense_nz }⟩

public theorem probeSpState_of_core {F0 : CNF Nat} {hp : BitVec 64} {h0 h h' : FullHdr}
    {ext ext' : List (BitVec 64)} {vs vs' : ArrVals}
    (hm6 : M6Geom hp ext') (hv : probeView h' = probeView h) (hcfg : h.CfgEq h')
    (hb : ProbeHdrBounds h') (hl : ArrLensOk h' probeArrs vs') (hfu : h'.fuel = h.fuel)
    (hc : ProbeCoreArrsEq vs vs') (hs : ProbeSpState F0 hp h0 h ext vs) :
    ProbeSpState F0 hp h0 h' ext' vs' :=
  { m6 := hm6
    cfg := hs.cfg.trans hcfg
    bounds := hb
    lens := hl
    inv := probeSparseInv_of_core hv hc hs.inv
    fuel := hfu ▸ hs.fuel }

public theorem probeDnState_of_core {F0 : CNF Nat} {hp : BitVec 64} {h0 h h' : FullHdr}
    {ext ext' : List (BitVec 64)} {vs vs' : ArrVals}
    (hm6 : M6Geom hp ext') (hv : probeView h' = probeView h) (hcfg : h.CfgEq h')
    (hb : ProbeHdrBounds h') (hl : ArrLensOk h' probeArrs vs') (hfu : h'.fuel = h.fuel)
    (hc : ProbeCoreArrsEq vs vs') (hs : ProbeDnState F0 hp h0 h ext vs) :
    ProbeDnState F0 hp h0 h' ext' vs' :=
  { m6 := hm6
    cfg := hs.cfg.trans hcfg
    bounds := hb
    lens := hl
    inv := probeDenseInv_of_core hv hc hs.inv
    fuel := hfu ▸ hs.fuel }

public theorem probeDnState_set_glueUsed {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {xs : List (BitVec 32)}
    (hxs : xs.length = vs.glue_used.length)
    (hx : (xs[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1)
    (hs : ProbeDnState F0 hp h0 h ext vs) :
    ProbeDnState F0 hp h0 h ext (vs.set .glue_used xs) :=
  { m6 := hs.m6
    cfg := hs.cfg
    bounds := hs.bounds
    lens := fun a ha => by
      cases a <;> first
        | (change xs.length = _; rw [hxs]; exact hs.lens .glue_used ha)
        | exact hs.lens _ ha
    inv := probeDenseInv_set_glueUsed xs hx hs.inv
    fuel := hs.fuel }

public theorem probeDnState_set_glueUsed_elem {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {i : Nat} (hi : i ≠ 23) (v : BitVec 32)
    (hs : ProbeDnState F0 hp h0 h ext vs) :
    ProbeDnState F0 hp h0 h ext (vs.set .glue_used (vs.glue_used.set i v)) :=
  probeDnState_set_glueUsed List.length_set
    (by obtain ⟨_, hw⟩ := hs.inv; rw [List.getElem?_set_ne hi]; exact hw.swp_sched_len_le) hs

public theorem probeSpState_set_glueUsed {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {xs : List (BitVec 32)}
    (hxs : xs.length = vs.glue_used.length)
    (hx : (xs[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1)
    (hs : ProbeSpState F0 hp h0 h ext vs) :
    ProbeSpState F0 hp h0 h ext (vs.set .glue_used xs) :=
  { m6 := hs.m6
    cfg := hs.cfg
    bounds := hs.bounds
    lens := fun a ha => by
      cases a <;> first
        | (change xs.length = _; rw [hxs]; exact hs.lens .glue_used ha)
        | exact hs.lens _ ha
    inv := by
      obtain ⟨F_cur, hw⟩ := hs.inv
      exact ⟨F_cur,
        { witness :=
            coreWitnessInv_congr_vals (vs₁ := vs) rfl rfl rfl rfl rfl rfl rfl rfl rfl hw.witness
          watch_ok := fun hoom' =>
            denseWatchLargeOk_congr (hw.watch_ok hoom') rfl rfl rfl rfl rfl rfl rfl
          cur_level_zero := hw.cur_level_zero
          marks_clear := hw.marks_clear
          arena_nodup := hw.arena_nodup
          last_learned := hw.last_learned
          first_red_ok := hw.first_red_ok
          dense_zero := hw.dense_zero
          swp_sched_len_le := hx }⟩
    fuel := hs.fuel }

public theorem probeSpState_set_glueUsed_elem {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {i : Nat} (hi : i ≠ 23) (v : BitVec 32)
    (hs : ProbeSpState F0 hp h0 h ext vs) :
    ProbeSpState F0 hp h0 h ext (vs.set .glue_used (vs.glue_used.set i v)) :=
  probeSpState_set_glueUsed List.length_set
    (by obtain ⟨_, hw⟩ := hs.inv; rw [List.getElem?_set_ne hi]; exact hw.swp_sched_len_le) hs

public theorem probeSpState_ret1 {F : ProbeExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} (hQ : ProbePost F F0 hp h0 R Q)
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) : Q (1#64, ()) m :=
  hQ 1#64 h ext vs m hs.m6 hs.cfg hs.bounds hs.lens hs.fuel (Or.inl rfl)
    (fun hc => by cases hc) (fun _ => hs.inv) hm

public theorem probeSpState_ret20 {F : ProbeExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} (hQ : ProbePost F F0 hp h0 R Q)
    (hs : ProbeSpState F0 hp h0 h ext vs) (hunsat : F0.Unsat)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) : Q (20#64, ()) m :=
  hQ 20#64 h ext vs m hs.m6 hs.cfg hs.bounds hs.lens hs.fuel (Or.inr rfl)
    (fun _ => hunsat) (fun hc => by cases hc) hm

public theorem probeDnState_ret20 {F : ProbeExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} (hQ : ProbePost F F0 hp h0 R Q)
    (hs : ProbeDnState F0 hp h0 h ext vs) (hunsat : F0.Unsat)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) : Q (20#64, ()) m :=
  hQ 20#64 h ext vs m hs.m6 hs.cfg hs.bounds hs.lens hs.fuel (Or.inr rfl)
    (fun _ => hunsat) (fun hc => by cases hc) hm

/-! ## 2. Watermark, Delay & Scaling Callee Wrappers (`Tiers`, `Limits`) -/

public theorem wp_probe_getWm {Γ : Env} {F : ProbeExtraFrame}
    (hGetWm : Γ.Has "kissat_get_watermark" (probeWmCallSpec [] [i64] F))
    {hp kind : BitVec 64} {hpArg kindArg : Arg Val i64} (hk8 : kind.toNat < 8)
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : ProbeHdrBounds h) (hl : ArrLensOk h probeArrs vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) (hhp : hpArg.val = hp) (hk : kindArg.val = kind)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : BitVec 64) h' ext' vs' m',
      M6Geom hp ext' → probeView h' = probeView h → h.CfgEq h' → ProbeHdrBounds h' →
      ArrLensOk h' probeArrs vs' → h'.fuel = h.fuel → h'.probing = h.probing →
      ProbeCoreArrsEq vs vs' → (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_get_watermark"
      (hpArg, kindArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hGetWm _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, hk]
  exact ⟨h, ext, vs, R, hk8, hm6, hb, hl, hm,
    fun r h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm' =>
      hpost r.1 h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm'⟩

public theorem wp_probe_setWm {Γ : Env} {F : ProbeExtraFrame}
    (hSetWm : Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] F))
    {hp kind val : BitVec 64} {hpArg kindArg valArg : Arg Val i64} (hk8 : kind.toNat < 8)
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : ProbeHdrBounds h) (hl : ArrLensOk h probeArrs vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp) (hk : kindArg.val = kind) (hval : valArg.val = val)
    {ret : List Ty} {k : Tup Val [] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ h' ext' vs' m',
      M6Geom hp ext' → probeView h' = probeView h → h.CfgEq h' → ProbeHdrBounds h' →
      ArrLensOk h' probeArrs vs' → h'.fuel = h.fuel → h'.probing = h.probing →
      ProbeCoreArrsEq vs vs' → (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "kissat_set_watermark"
      (hpArg, kindArg, valArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hSetWm _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, hk, hval]
  exact ⟨h, ext, vs, R, hk8, hm6, hb, hl, hm,
    fun _ h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm' =>
      hpost h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm'⟩

public theorem wp_probe_delaying {Γ : Env} {F : ProbeExtraFrame}
    (hDelay : Γ.Has "kissat_delaying" (probeHPresSpec [i64] [.bool] F))
    {hp id : BitVec 64} {hpArg idArg : Arg Val i64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : ProbeHdrBounds h) (hl : ArrLensOk h probeArrs vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) (hhp : hpArg.val = hp) (hid : idArg.val = id)
    {ret : List Ty} {k : Tup Val [.bool] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : Bool) h' ext' vs' m',
      M6Geom hp ext' → probeView h' = probeView h → h.CfgEq h' → ProbeHdrBounds h' →
      ArrLensOk h' probeArrs vs' → h'.fuel = h.fuel → h'.probing = h.probing →
      ProbeCoreArrsEq vs vs' → (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_delaying"
      (hpArg, idArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hDelay _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, hid]
  exact ⟨h, ext, vs, R, hm6, hb, hl, hm,
    fun r h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm' =>
      hpost r.1 h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm'⟩

public theorem wp_probe_reduceDelay {Γ : Env} {F : ProbeExtraFrame}
    (hRed : Γ.Has "kissat_reduce_delay" (probeHPresSpec [i64] [] F))
    {hp id : BitVec 64} {hpArg idArg : Arg Val i64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : ProbeHdrBounds h) (hl : ArrLensOk h probeArrs vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) (hhp : hpArg.val = hp) (hid : idArg.val = id)
    {ret : List Ty} {k : Tup Val [] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ h' ext' vs' m',
      M6Geom hp ext' → probeView h' = probeView h → h.CfgEq h' → ProbeHdrBounds h' →
      ArrLensOk h' probeArrs vs' → h'.fuel = h.fuel → h'.probing = h.probing →
      ProbeCoreArrsEq vs vs' → (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_reduce_delay"
      (hpArg, idArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hRed _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, hid]
  exact ⟨h, ext, vs, R, hm6, hb, hl, hm,
    fun _ h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm' =>
      hpost h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm'⟩

public theorem wp_probe_bumpDelay {Γ : Env} {F : ProbeExtraFrame}
    (hBump : Γ.Has "kissat_bump_delay" (probeHPresSpec [i64] [] F))
    {hp id : BitVec 64} {hpArg idArg : Arg Val i64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : ProbeHdrBounds h) (hl : ArrLensOk h probeArrs vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) (hhp : hpArg.val = hp) (hid : idArg.val = id)
    {ret : List Ty} {k : Tup Val [] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ h' ext' vs' m',
      M6Geom hp ext' → probeView h' = probeView h → h.CfgEq h' → ProbeHdrBounds h' →
      ArrLensOk h' probeArrs vs' → h'.fuel = h.fuel → h'.probing = h.probing →
      ProbeCoreArrsEq vs vs' → (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_bump_delay"
      (hpArg, idArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hBump _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, hid]
  exact ⟨h, ext, vs, R, hm6, hb, hl, hm,
    fun _ h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm' =>
      hpost h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' hpr' hca' hm'⟩

public theorem wp_probe_scaleDeltaProbe {Γ : Env} {F : ProbeExtraFrame}
    (hScale : Γ.Has "kissat_scale_delta_probe" (scaleDeltaProbeSpecWith F))
    {hp delta : BitVec 64} {hpArg dArg : Arg Val i64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : ProbeHdrBounds h) (hl : ArrLensOk h probeArrs vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) (hhp : hpArg.val = hp) (hd : dArg.val = delta)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ r : BitVec 64, wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_scale_delta_probe"
      (hpArg, dArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hScale _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, hd]
  exact ⟨h, ext, vs, R, hm6, hb, hl, hm, hpost⟩

/-! ## 3. Mode-Transition & Sparse/Dense Probing Callee Wrappers -/

public theorem wp_probe_enterDense {Γ : Env} {F : ProbeExtraFrame}
    (hEnter : Γ.Has "kissat_enter_dense_mode" (probeEnterDenseCallSpec [] F))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [.bool] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hkT : ∀ h' ext' vs' m',
      ProbeDnState F0 hp h0 h' ext' vs' →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (true, PUnit.unit)) m')
    (hkF : ∀ h' ext' vs' m',
      ProbeSpState F0 hp h0 h' ext' vs' →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (false, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_enter_dense_mode" (hpArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hEnter _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm, ?_⟩
  intro ok h' ext' vs' m' hm6' hcfg' hb' hl' _ hfl' hdn' hsp' hm'
  cases ok
  · exact hkF h' ext' vs' m'
      ⟨hm6', hs.cfg.trans hcfg', hb', hl', hsp' rfl, Nat.le_trans hfl' hs.fuel⟩ hm'
  · exact hkT h' ext' vs' m'
      ⟨hm6', hs.cfg.trans hcfg', hb', hl', hdn' rfl, Nat.le_trans hfl' hs.fuel⟩ hm'

public theorem wp_probe_enterDenseEx {Γ : Env} {F : ProbeExtraFrame}
    (hEnter : Γ.Has "kissat_enter_dense_mode_extended" (probeEnterDenseCallSpec [.bool] F))
    {F0 : CNF Nat} {hp : BitVec 64} {conn : Bool}
    {hpArg : Arg Val i64} {connArg : Arg Val .bool}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp) (hconn : connArg.val = conn)
    {ret : List Ty} {k : Tup Val [.bool] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hkT : ∀ h' ext' vs' m',
      ProbeDnState F0 hp h0 h' ext' vs' →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (true, PUnit.unit)) m')
    (hkF : ∀ h' ext' vs' m',
      ProbeSpState F0 hp h0 h' ext' vs' →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (false, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, .bool]) "kissat_enter_dense_mode_extended"
      (hpArg, connArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hEnter _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, hconn]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm, ?_⟩
  intro ok h' ext' vs' m' hm6' hcfg' hb' hl' _ hfl' hdn' hsp' hm'
  cases ok
  · exact hkF h' ext' vs' m'
      ⟨hm6', hs.cfg.trans hcfg', hb', hl', hsp' rfl, Nat.le_trans hfl' hs.fuel⟩ hm'
  · exact hkT h' ext' vs' m'
      ⟨hm6', hs.cfg.trans hcfg', hb', hl', hdn' rfl, Nat.le_trans hfl' hs.fuel⟩ hm'

public theorem probe_denseRoundtripOk {h : FullHdr} (hb : ProbeHdrBounds h)
    {vs : ArrVals} (hl : ArrLensOk h probeArrs vs) :
    DenseRoundtripOk h vs.values vs.level vs.lit_mark vs.watch_vec vs.watch_stk vs.wsort
      vs.scratch_buf :=
  { max_vars_lt := hb.dense.max_vars_lt
    wcap_lt := hb.dense.wcap_lt
    scratch_cap_lt := hb.caps.scratch_cap_lt
    cur_vars_le := hb.dense.cur_vars_le
    wlen_le := hb.dense.wlen_le
    vals_len := hl .values (by decide)
    lvl_len := hl .level (by decide)
    lm_len := hl .lit_mark (by decide)
    wvec_len := hl .watch_vec (by decide)
    wstk_len := hl .watch_stk (by decide)
    wsort_len := hl .wsort (by decide)
    scr_len := hl .scratch_buf (by decide) }

public theorem arrLensOk_after_roundtrip {h : FullHdr} {oom' wlen' wusable' nb' : BitVec 64}
    {lm' : List (BitVec 8)} {wvec' wstk' wsort' scr' : List (BitVec 32)} {vs : ArrVals}
    (hl : ArrLensOk h probeArrs vs)
    (hdr' : DenseRoundtripOk
      ((((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_num_binary nb')
      vs.values vs.level lm' wvec' wstk' wsort' scr') :
    let h' := (((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_num_binary nb'
    let vs' := ((((vs.set .lit_mark lm').set .watch_vec wvec').set .watch_stk wstk').set
      .wsort wsort').set .scratch_buf scr'
    ArrLensOk h' probeArrs vs' := fun a ha => by
  have hcfg : h.CfgEq
      ((((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_num_binary nb') := rfl
  cases a <;> (
    dsimp only [ArrVals.get, ArrVals.set]
    first
    | exact hdr'.lm_len
    | exact hdr'.wvec_len
    | exact hdr'.wstk_len
    | exact hdr'.wsort_len
    | exact hdr'.scr_len
    | (rw [expectedArrLen_congr_hdr hcfg]; exact hl _ ha))

public theorem wp_probe_enterDenseCong {Γ : Env} {F : ProbeExtraFrame}
    (hEnter : Γ.Has "kissat_enter_dense_mode_cong" (probeEnterDenseCallSpec [] F))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [.bool] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hkT : ∀ h' ext' vs' m',
      ProbeDnState F0 hp h0 h' ext' vs' →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (true, PUnit.unit)) m')
    (hkF : ∀ h' ext' vs' m',
      ProbeSpState F0 hp h0 h' ext' vs' →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k (false, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_enter_dense_mode_cong"
      (hpArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hEnter _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm, ?_⟩
  intro ok h' ext' vs' m' hm6' hcfg' hb' hl' _ hfl' hdn' hsp' hm'
  cases ok
  · exact hkF h' ext' vs' m'
      ⟨hm6', hs.cfg.trans hcfg', hb', hl', hsp' rfl, Nat.le_trans hfl' hs.fuel⟩ hm'
  · exact hkT h' ext' vs' m'
      ⟨hm6', hs.cfg.trans hcfg', hb', hl', hdn' rfl, Nat.le_trans hfl' hs.fuel⟩ hm'

public theorem wp_probe_flushTrail {Γ : Env} {F : ProbeExtraFrame}
    (hFlush : Γ.Has "kissat_flush_trail" (probeFlushTrailSpecWith F))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : BitVec 64) h' ext' vs' m',
      M6Geom hp ext' → h0.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
      h'.fuel.toNat ≤ h0.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) → (r ≠ 20#64 → ProbeSparseInv F0 h' vs') →
      h'.probing = h.probing →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_flush_trail" (hpArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hFlush _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm,
    fun r h' ext' vs' m' hm6' hcfg' hb' hl' hfl' hr h20 hsp' hpr' hm' =>
      hpost r h' ext' vs' m' hm6' (hs.cfg.trans hcfg') hb' hl'
        (Nat.le_trans hfl' hs.fuel) hr h20 hsp' hpr' hm'⟩

public theorem wp_probe_resumeSparse {Γ : Env} {F : ProbeExtraFrame}
    (hRes : Γ.Has "kissat_resume_sparse_nosort" (probeResumeSparseSpecWith F))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeDnState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : BitVec 64) h' ext' vs' m',
      M6Geom hp ext' → h0.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
      h'.fuel.toNat ≤ h0.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) → (r ≠ 20#64 → ProbeSparseInv F0 h' vs') →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_resume_sparse_nosort" (hpArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hRes _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm,
    fun r h' ext' vs' m' hm6' hcfg' hb' hl' hsp' hfl' hr h20 hm' =>
      hpost r h' ext' vs' m' hm6' (hs.cfg.trans hcfg') hb' hl'
        (Nat.le_trans hfl' hs.fuel) hr h20 hsp' hm'⟩

public theorem wp_probe_transRed {Γ : Env} {F : ProbeExtraFrame}
    (hTr : Γ.Has "kissat_transitive_reduction" (probeTransRedSpecWith F))
    {F0 : CNF Nat} {hp tl : BitVec 64} {hpArg tlArg : Arg Val i64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp) (htl : tlArg.val = tl)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : BitVec 64) h' ext' vs' m',
      ProbeSpState F0 hp h0 h' ext' vs' → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) "kissat_transitive_reduction"
      (hpArg, tlArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hTr _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp, htl]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm,
    fun r h' ext' vs' m' hm6' hcfg' hb' hl' hsp' hfl' _ hr h20 hm' =>
      hpost r h' ext' vs' m'
        ⟨hm6', hs.cfg.trans hcfg', hb', hl', hsp', Nat.le_trans hfl' hs.fuel⟩ hr h20 hm'⟩

public theorem wp_probe_sparseM6 {Γ : Env} {fn : String} {args : List Ty}
    {F : ProbeExtraFrame} (hCall : Γ.Has fn (probeSparseM6CallSpec args F))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {restArgs : Tup (Arg Val) args}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : BitVec 64) h' ext' vs' m',
      ProbeSpState F0 hp h0 h' ext' vs' → (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := i64 :: args) fn (hpArg, restArgs) k) m := by
  refine wp_call_of_spec _ _ (hCall _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm,
    fun r h' ext' vs' m' hm6' hcfg' hb' hl' hfl' hr h20 hsp' hm' =>
      hpost r h' ext' vs' m'
        ⟨hm6', hs.cfg.trans hcfg', hb', hl', hsp', Nat.le_trans hfl' hs.fuel⟩ hr h20 hm'⟩

public theorem wp_probe_subst {Γ : Env} {F : ProbeExtraFrame}
    (hCall : Γ.Has "kissat_substitute" (probeSparseM6CallSpec [] F false))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : BitVec 64) h' ext' vs' m',
      M6Geom hp ext' → h0.CfgEq h' → ProbeHdrBounds h' → ArrLensOk h' probeArrs vs' →
      h'.fuel.toNat ≤ h0.fuel.toNat → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (r = 1#64 → ProbeSparseInv F0 h' vs') →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_substitute" (hpArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hCall _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm,
    fun r h' ext' vs' m' hm6' hcfg' hb' hl' hfl' hr h20 hsp' hm' =>
      hpost r h' ext' vs' m' hm6' (hs.cfg.trans hcfg') hb' hl' (Nat.le_trans hfl' hs.fuel)
        hr h20 hsp' hm'⟩

public theorem wp_probe_dense {Γ : Env} {fn : String} {args : List Ty} {r20Ok : Bool}
    {F : ProbeExtraFrame} (hCall : Γ.Has fn (probeDenseCallSpec args r20Ok F))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {restArgs : Tup (Arg Val) args}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeDnState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [i64] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ (r : BitVec 64) h' vs' m',
      ProbeDnState F0 hp h0 h' ext vs' → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
      (if r20Ok then r = 1#64 ∨ r = 20#64 else r = 1#64) → (r = 20#64 → F0.Unsat) →
      (ProbeMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → wp Γ Q X (k (r, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := i64 :: args) fn (hpArg, restArgs) k) m := by
  refine wp_call_of_spec _ _ (hCall _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm,
    fun r h' vs' m' hcfg' hb' hl' hdn' hcv' hfl' hr h20 hm' =>
      hpost r h' vs' m'
        ⟨hs.m6, hs.cfg.trans hcfg', hb', hl', hdn', Nat.le_trans hfl' hs.fuel⟩
        hcv' hr h20 hm'⟩

public theorem wp_probe_classify {Γ : Env}
    {F : ProbeExtraFrame} (hCall : Γ.Has "kissat_classify" (classifySpecWith F))
    {F0 : CNF Nat} {hp : BitVec 64} {hpArg : Arg Val i64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp)
    {ret : List Ty} {k : Tup Val [] → Expr Val Cont ret} {Q : Post ret} {X : XPost}
    (hpost : ∀ h' ext' vs' m',
      ProbeSpState F0 hp h0 h' ext' vs' →
      (ProbeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      wp Γ Q X (k PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64]) "kissat_classify" (hpArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hCall _ _ _ _ ?_)
  dsimp only [vals]; rw [hhp]
  refine ⟨F0, h, ext, vs, R, hs.m6, hs.bounds, hs.lens, hs.inv, hm,
    fun h' ext' vs' m' hm6' hcfg' hb' hl' hfl' hsp' hm' =>
      hpost h' ext' vs' m'
        ⟨hm6', hs.cfg.trans hcfg', hb', hl', hsp', hfl' ▸ hs.fuel⟩ hm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Probe
