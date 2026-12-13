/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Calls
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Shared Sub-Phase & Heap-Pack Helpers for `kissat_probe` (`Proofs.Probe.CommonPhases`)

Provides:
1. Header-store repacking (`probeMem_set_hdr_of_frame`, `probeSpState_set_probing`,
   `probeSpState_set_probings`, `probeSpState_set_probe_limit`, `probeDnState_set_probing`).
2. Array extract/restore helpers for `glue_used` (word-32 clear in sweep) and `flags`
   (unassigned active-variable counting loop).
3. Exit watermark + return helpers (`wp_probe_finish_ret20_sp`, `wp_probe_finish_ret20_dn`,
   `wp_probe_finish_ret1`).

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Src.Probe

/-! ## 1. Header-Store Repacking & State Updates -/

public theorem probeMem_set_hdr_of_frame {F : ProbeExtraFrame} (hF : ProbeExtraFrameOk F)
    {hp : BitVec 64} {h h' : FullHdr} (hfr : DenseHdrFrame h h')
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h'.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆
      (ArrSet h probeArrs vs ⋆ (swpSchedRegion h ⋆ (F hp h ⋆ R))))) m) :
    (ProbeMem hp h' ext vs ⋆ F hp h' ⋆ R) m := by
  rw [ArrSet.congr_hdr hfr.cfg, ← swpSchedRegion_cfgEq hfr.cfg, hF hp h h' hfr] at hm
  unfold ProbeMem
  framecalc using hm

public theorem probeSpState_set_probing {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (v : BitVec 64)
    (hs : ProbeSpState F0 hp h0 h ext vs) :
    ProbeSpState F0 hp h0 (h.set_probing v) ext vs :=
  probeSpState_of_view (probeView_set_probing h v) rfl rfl hs

public theorem probeDnState_set_probing {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (v : BitVec 64)
    (hs : ProbeDnState F0 hp h0 h ext vs) :
    ProbeDnState F0 hp h0 (h.set_probing v) ext vs :=
  probeDnState_of_view (probeView_set_probing h v) rfl rfl hs

public theorem probeSpState_set_probings {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (v : BitVec 64)
    (hs : ProbeSpState F0 hp h0 h ext vs) :
    ProbeSpState F0 hp h0 (h.set_probings v) ext vs :=
  probeSpState_of_view (probeView_set_probings h v) rfl rfl hs

public theorem probeSpState_set_probe_limit {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (v : BitVec 64)
    (hs : ProbeSpState F0 hp h0 h ext vs) :
    ProbeSpState F0 hp h0 (h.set_probe_limit v) ext vs :=
  probeSpState_of_view (probeView_set_probe_limit h v) rfl rfl hs

/-! ## 2. `glue_used` & `flags` Extraction / Restoration -/

public theorem glueUsed_len_64 {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h probeArrs vs) : vs.glue_used.length = 64 :=
  hl .glue_used glueUsed_mem_probeArrs

public theorem probeMem_extract_glueUsed {F : ProbeExtraFrame} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) :
    (array (t := i32) h.glue_used vs.glue_used ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (probeArrs.erase .glue_used) vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R)) m := by
  unfold ProbeMem at hm
  rw [ArrSet.extract (a := .glue_used) glueUsed_mem_probeArrs] at hm
  dsimp only [arrAtom, ArrVals.get] at hm
  framecalc using hm

public theorem probeMem_insert_glueUsed {F : ProbeExtraFrame} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.glue_used xs ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (probeArrs.erase .glue_used) vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R)) m) :
    (ProbeMem hp h ext (vs.set .glue_used xs) ⋆ F hp h ⋆ R) m := by
  have hrem : ArrSet h (probeArrs.erase .glue_used) vs =
      ArrSet h (probeArrs.erase .glue_used) (vs.set .glue_used xs) :=
    ArrSet.congr_vals fun a ha => by
      have hne : a ≠ .glue_used := by
        intro heq; subst heq
        exact absurd ha (by decide)
      cases a <;> first | exact absurd rfl hne | rfl
  rw [hrem] at hm
  unfold ProbeMem
  rw [ArrSet.extract (a := .glue_used) glueUsed_mem_probeArrs]
  change ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    (array (t := i32) h.glue_used xs ⋆
      ArrSet h (probeArrs.erase .glue_used) (vs.set .glue_used xs))) ⋆
    swpSchedRegion h ⋆ F hp h ⋆ R) m
  framecalc using hm

public theorem probeMem_extract_flags {F : ProbeExtraFrame} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (probeArrs.erase .flags) vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R)) m := by
  unfold ProbeMem at hm
  rw [ArrSet.extract (a := .flags) flags_mem_probeArrs] at hm
  dsimp only [arrAtom, ArrVals.get] at hm
  framecalc using hm

public theorem probeMem_restore_flags {F : ProbeExtraFrame} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (probeArrs.erase .flags) vs ⋆ swpSchedRegion h ⋆ F hp h ⋆ R)) m) :
    (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m := by
  unfold ProbeMem
  rw [ArrSet.extract (a := .flags) flags_mem_probeArrs]
  dsimp only [arrAtom, ArrVals.get]
  framecalc using hm

/-! ## 3. Shared Exit Helpers (`set_watermark(0)` + `return`) -/

public theorem wp_probe_finish_ret20_hdr {Γ : Env} {F : ProbeExtraFrame}
    (hSetWm : Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] F))
    {F0 : CNF Nat} {hp kind val : BitVec 64}
    {hpArg kindArg valArg retArg : Arg Val i64}
    (hk8 : kind.toNat < 8)
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hQ : ProbePost F F0 hp h0 R Q)
    (hm6 : M6Geom hp ext) (hcfg : h0.CfgEq h) (hb : ProbeHdrBounds h)
    (hl : ArrLensOk h probeArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat) (hunsat : F0.Unsat)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp) (hk : kindArg.val = kind) (hval : valArg.val = val)
    (hret : retArg.val = 20#64)
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hk_eq : k PUnit.unit = Expr.ret (retArg, PUnit.unit)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "kissat_set_watermark"
      (hpArg, kindArg, valArg, PUnit.unit) k) m := by
  refine wp_probe_setWm hSetWm hk8 hm6 hb hl hm hhp hk hval ?_
  intro h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' _ _ hm'
  rw [hk_eq]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hret]
        exact hQ 20#64 h' ext' vs' m' hm6' (hc'.trans hcfg) hb' hl'
          (Nat.le_trans (hfu' ▸ Nat.le_refl _) hfl) (Or.inr rfl)
          (fun _ => hunsat) (fun hc => by cases hc) hm'

public theorem wp_probe_finish_ret20_setProbing {Γ : Env} {F : ProbeExtraFrame}
    (hSetWm : Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] F))
    {F0 : CNF Nat} {hp kind val savedProb : BitVec 64}
    {hpArg kindArg valArg retArg : Arg Val i64}
    (hk8 : kind.toNat < 8)
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hQ : ProbePost F F0 hp h0 R Q)
    (hm6 : M6Geom hp ext) (hcfg : h0.CfgEq h) (hb : ProbeHdrBounds h)
    (hl : ArrLensOk h probeArrs vs) (hfl : h.fuel.toNat ≤ h0.fuel.toNat) (hunsat : F0.Unsat)
    (hm : (ProbeMem hp (h.set_probing savedProb) ext vs ⋆
      F hp (h.set_probing savedProb) ⋆ R) m)
    (hhp : hpArg.val = hp) (hk : kindArg.val = kind) (hval : valArg.val = val)
    (hret : retArg.val = 20#64)
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hk_eq : k PUnit.unit = Expr.ret (retArg, PUnit.unit)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "kissat_set_watermark"
      (hpArg, kindArg, valArg, PUnit.unit) k) m := by
  have hb' : ProbeHdrBounds (h.set_probing savedProb) :=
    { dense :=
        { max_vars_lt := hb.dense.max_vars_lt
          arena_cap_lt := hb.dense.arena_cap_lt
          wcap_lt := hb.dense.wcap_lt
          cur_vars_le := hb.dense.cur_vars_le
          arena_len_le := hb.dense.arena_len_le
          wlen_le := hb.dense.wlen_le
          trail_end_le := hb.dense.trail_end_le
          propagated_le := hb.dense.propagated_le }
      caps := ⟨hb.caps.delayed_cap_lt, hb.caps.scratch_cap_lt⟩
      tmp_len_le := hb.tmp_len_le
      min_clr_len_le := hb.min_clr_len_le
      extend_cap_lt := hb.extend_cap_lt
      red_cap_lt := hb.red_cap_lt
      extend_len_le := hb.extend_len_le }
  exact wp_probe_finish_ret20_hdr (h := h.set_probing savedProb) hSetWm hk8 hQ hm6 hcfg hb'
    (fun a ha => hl a ha) hfl hunsat hm hhp hk hval hret hk_eq

public theorem wp_probe_finish_ret20_sp {Γ : Env} {F : ProbeExtraFrame}
    (hSetWm : Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] F))
    {F0 : CNF Nat} {hp kind val : BitVec 64}
    {hpArg kindArg valArg retArg : Arg Val i64}
    (hk8 : kind.toNat < 8)
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hQ : ProbePost F F0 hp h0 R Q)
    (hs : ProbeSpState F0 hp h0 h ext vs) (hunsat : F0.Unsat)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp) (hk : kindArg.val = kind) (hval : valArg.val = val)
    (hret : retArg.val = 20#64)
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hk_eq : k PUnit.unit = Expr.ret (retArg, PUnit.unit)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "kissat_set_watermark"
      (hpArg, kindArg, valArg, PUnit.unit) k) m :=
  wp_probe_finish_ret20_hdr hSetWm hk8 hQ hs.m6 hs.cfg hs.bounds hs.lens hs.fuel hunsat hm
    hhp hk hval hret hk_eq

public theorem wp_probe_finish_ret20_dn {Γ : Env} {F : ProbeExtraFrame}
    (hSetWm : Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] F))
    {F0 : CNF Nat} {hp kind val : BitVec 64}
    {hpArg kindArg valArg retArg : Arg Val i64}
    (hk8 : kind.toNat < 8)
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hQ : ProbePost F F0 hp h0 R Q)
    (hs : ProbeDnState F0 hp h0 h ext vs) (hunsat : F0.Unsat)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp) (hk : kindArg.val = kind) (hval : valArg.val = val)
    (hret : retArg.val = 20#64)
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hk_eq : k PUnit.unit = Expr.ret (retArg, PUnit.unit)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "kissat_set_watermark"
      (hpArg, kindArg, valArg, PUnit.unit) k) m := by
  refine wp_probe_setWm hSetWm hk8 hs.m6 hs.bounds hs.lens hm hhp hk hval ?_
  intro h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' _ hca' hm'
  rw [hk_eq]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hret]
        exact probeDnState_ret20 hQ
          (probeDnState_of_core hm6' hv' hc' hb' hl' hfu' hca' hs) hunsat hm'

public theorem wp_probe_finish_ret1 {Γ : Env} {F : ProbeExtraFrame}
    (hSetWm : Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] F))
    {F0 : CNF Nat} {hp kind val : BitVec 64}
    {hpArg kindArg valArg retArg : Arg Val i64}
    (hk8 : kind.toNat < 8)
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hQ : ProbePost F F0 hp h0 R Q)
    (hs : ProbeSpState F0 hp h0 h ext vs)
    (hm : (ProbeMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hhp : hpArg.val = hp) (hk : kindArg.val = kind) (hval : valArg.val = val)
    (hret : retArg.val = 1#64)
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hk_eq : k PUnit.unit = Expr.ret (retArg, PUnit.unit)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "kissat_set_watermark"
      (hpArg, kindArg, valArg, PUnit.unit) k) m := by
  refine wp_probe_setWm hSetWm hk8 hs.m6 hs.bounds hs.lens hm hhp hk hval ?_
  intro h' ext' vs' m' hm6' hv' hc' hb' hl' hfu' _ hca' hm'
  rw [hk_eq]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hret]
        exact probeSpState_ret1 hQ
          (probeSpState_of_core hm6' hv' hc' hb' hl' hfu' hca' hs) hm'

/-! ## 4. HOAS Branch Projectors & Shared `kissat_probe` Prelude/Tail Shell -/

@[expose] public def probeDummyVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => BitVec.zero n
  | .float f => BitVec.zero f.width
  | .pair a b => (probeDummyVal a, probeDummyVal b)

@[expose] public def probeDummyTup : (ts : List Ty) → Tup Val ts
  | [] => PUnit.unit
  | t :: ts => (probeDummyVal t, probeDummyTup ts)

@[expose] public def eSkipLet {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .let_ _ k => k (probeDummyTup _)
  | e => e

@[expose] public def eLd64 {rs : List Ty} (v : BitVec 64) : Expr Val Cont rs → Expr Val Cont rs
  | .load (.bits 64) _ k => k v
  | e => e

@[expose] public def eSkipStore {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .store _ _ k => k
  | e => e

@[expose] public def eCall64 {rs : List Ty} (v : BitVec 64) : Expr Val Cont rs → Expr Val Cont rs
  | .call (bs := [Ty.bits 64]) _ _ k => k (v, PUnit.unit)
  | e => e

@[expose] public def eJnzT {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ t _ => t
  | e => e

@[expose] public def eJnzE {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ _ f => f
  | e => e

@[expose] public def eGrpBody0 {rs : List Ty} (J : Cont []) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) _ k => k (J, PUnit.unit)
  | e => e

@[expose] public def eGrpHead0 {rs : List Ty} (J : Cont []) : Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := [[]]) bs _ => (bs (J, PUnit.unit)).get .here PUnit.unit
  | e => e

@[expose] public def eGrpHead1 {rs : List Ty} {t : Ty} (J : Cont [t]) (x : Val t) :
    Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := [ts]) bs _) =>
    if h : ts = [t] then (bs (h ▸ J, PUnit.unit)).get .here (h ▸ (x, PUnit.unit)) else e
  | e => e

@[expose] public def eGrpHead2 {rs : List Ty} {t1 t2 : Ty} (J : Cont [t1, t2])
    (x1 : Val t1) (x2 : Val t2) : Expr Val Cont rs → Expr Val Cont rs
  | e@(.group (sig := [ts]) bs _) =>
    if h : ts = [t1, t2] then (bs (h ▸ J, PUnit.unit)).get .here (h ▸ (x1, x2, PUnit.unit))
    else e
  | e => e

/-- Exact `Expr` of `kissat_probe` immediately after entering the `if (initial)` or `else`
branch, parameterized by `(hp, initial, dt, saved_prob, J_t)`. -/
@[expose] public def probeCommonDummyCont0 : Cont [] := fun _ _ => True

@[expose] public def probeAfterTailGroup (hp : BitVec 64) (initial : Bool)
    (dt saved_prob : BitVec 64) (J_t : Cont []) : Expr Val Cont [i64] :=
  let e_pre := eSkipStore (eSkipLet (eLd64 saved_prob (eSkipLet
    (kissat_probe_body Val Cont (hp, initial, PUnit.unit)))))
  let e0 := eCall64 dt (eGrpHead0 probeCommonDummyCont0 e_pre)
  let e1 := eSkipStore (eSkipLet (eSkipLet (eLd64 0#64 (eSkipLet e0))))
  eGrpBody0 J_t e1

@[expose] public def probeInitBranchExpr (hp dt saved_prob : BitVec 64) (J_t : Cont []) :
    Expr Val Cont [i64] :=
  eJnzT (probeAfterTailGroup hp true dt saved_prob J_t)

@[expose] public def probeLoopBranchExpr (hp dt saved_prob : BitVec 64) (J_t : Cont []) :
    Expr Val Cont [i64] :=
  eJnzE (probeAfterTailGroup hp false dt saved_prob J_t)

/-- Shared `kissat_probe` outer shell: executes `kissat_probe_delta_ticks`, increments
`probings`, saves/sets `probing := 1`, verifies the shared `kissat_classify` + `!initial` scaling +
exit watermark tail block `J_t`, and dispatches `initial = true` vs `initial = false`. -/
public theorem wp_probe_shell (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F)
    (hp : BitVec 64) (initial : Bool) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (F0 : CNF Nat) (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop)
    (hm60 : M6Geom hp ext0) (hb0 : ProbeHdrBounds h0) (hl0 : ArrLensOk h0 probeArrs vs0)
    (hsp0 : ProbeSparseInv F0 h0 vs0)
    (hm0 : (ProbeMem hp h0 ext0 vs0 ⋆ F hp h0 ⋆ R) m)
    (hQ : ProbePost F F0 hp h0 R Q)
    (hInit : initial = true →
      ∀ (dt : BitVec 64) (h2 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals)
        (m2 : Mem 64) (J_t : Cont []),
        ProbeSpState F0 hp h0 h2 ext1 vs1 →
        (ProbeMem hp h2 ext1 vs1 ⋆ F hp h2 ⋆ R) m2 →
        (∀ (x : Tup Val []) (mt : Mem 64),
          (∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
            (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) → J_t x mt) →
        wp Γ Q X (probeInitBranchExpr hp dt h0.probing J_t) m2)
    (hLoop : initial = false →
      ∀ (dt : BitVec 64) (h2 : FullHdr) (ext1 : List (BitVec 64)) (vs1 : ArrVals)
        (m2 : Mem 64) (J_t : Cont []),
        ProbeSpState F0 hp h0 h2 ext1 vs1 →
        (ProbeMem hp h2 ext1 vs1 ⋆ F hp h2 ⋆ R) m2 →
        (∀ (x : Tup Val []) (mt : Mem 64),
          (∃ ht et vt, ProbeSpState F0 hp h0 ht et vt ∧
            (ProbeMem hp ht et vt ⋆ F hp ht ⋆ R) mt) → J_t x mt) →
        wp Γ Q X (probeLoopBranchExpr hp dt h0.probing J_t) m2) :
    Func.wp Γ kissat_probe_body (hp, initial, PUnit.unit) m Q X := by
  unfold Func.wp kissat_probe_body
  have hs0 : ProbeSpState F0 hp h0 h0 ext0 vs0 :=
    ⟨hm60, rfl, hb0, hl0, hsp0, Nat.le_refl _⟩
  have hm0_unp : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      ArrSet h0 probeArrs vs0 ⋆ swpSchedRegion h0 ⋆ F hp h0 ⋆ R) m := by
    unfold ProbeMem at hm0; framecalc using hm0
  sym =>
    fsteps_nogrp
    · ftactic => {
        rename_i m_p0 hm_p0
        let h_p0 := h0.set_probing 1#64
        have hfr_p0 : DenseHdrFrame h0 h_p0 := denseHdrFrame_set_probing h0 1#64
        have hm_p0' : (ProbeMem hp h_p0 ext0 vs0 ⋆ F hp h_p0 ⋆ R) m_p0 :=
          probeMem_set_hdr_of_frame hF hfr_p0 hm_p0
        clear hm_p0 hm0_unp hm0
        have hs_p0 : ProbeSpState F0 hp h0 h_p0 ext0 vs0 :=
          probeSpState_set_probing 1#64 hs0
        refine wp_join_group (ts := [])
          (fun _ m_en => ∃ h_en ext_en vs_en,
            ProbeSpState F0 hp h0 h_en ext_en vs_en ∧
            (ProbeMem hp h_en ext_en vs_en ⋆ F hp h_en ⋆ R) m_en) ?_ ?_
        · rintro _ ⟨⟩ m_en ⟨h_en, ext_en, vs_en, hs_en, hm_en⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => {
                refine wp_call_of_spec _ _ ?_
                dsimp only [LeanQbe.T.vals, Arg.val]
                apply deps.probeDt
                refine ⟨h_en, ext_en, vs_en, R, hs_en.m6, hs_en.bounds, hs_en.lens, hm_en, ?_⟩
                rintro ⟨dt, ⟨⟩⟩ h_d ext1 vs_d m1 hm6_1 hv_d hc_d hb_d hl_d hfu_d _hpr_d hca_d hm1
                have hs_d : ProbeSpState F0 hp h0 h_d ext1 vs_d :=
                  probeSpState_of_core hm6_1 hv_d hc_d hb_d hl_d hfu_d hca_d hs_en
                have hm1' : (Eq (h_d.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                    ArrSet h_d probeArrs vs_d ⋆ swpSchedRegion h_d ⋆ F hp h_d ⋆ R) m1 := by
                  unfold ProbeMem at hm1; framecalc using hm1
                clear hm1
                sym =>
                  fsteps_nogrp
                  · ftactic => {
                      rename_i m_s hm_s
                      let h2 := h_d.set_probings (h_d.probings + 1#64)
                      have hfrd2 : DenseHdrFrame h_d h2 := denseHdrFrame_set_probings h_d _
                      have hm2 : (ProbeMem hp h2 ext1 vs_d ⋆ F hp h2 ⋆ R) m_s :=
                        probeMem_set_hdr_of_frame hF hfrd2 hm_s
                      clear hm_s hm1'
                      have hs2 : ProbeSpState F0 hp h0 h2 ext1 vs_d :=
                        probeSpState_set_probings (h_d.probings + 1#64) hs_d
                      refine wp_join_group (ts := [])
                        (fun _ m_t => ∃ h_t ext_t vs_t,
                          ProbeSpState F0 hp h0 h_t ext_t vs_t ∧
                          (ProbeMem hp h_t ext_t vs_t ⋆ F hp h_t ⋆ R) m_t) ?_ ?_
                      · rintro _ ⟨⟩ m_t ⟨h_t, ext_t, vs_t, hs_t, hm_t⟩
                        rw [Blocks.get_here]
                        refine wp_join_group (ts := [])
                          (fun _ m_fl => ∃ h_fl ext_fl vs_fl,
                            ProbeSpState F0 hp h0 h_fl ext_fl vs_fl ∧
                            (ProbeMem hp h_fl ext_fl vs_fl ⋆ F hp h_fl ⋆ R) m_fl) ?_ ?_
                        · rintro _ ⟨⟩ m_fl ⟨h_fl, ext_fl, vs_fl, hs_fl, hm_fl⟩
                          rw [Blocks.get_here]
                          refine wp_probe_classify deps.classify hs_fl hm_fl rfl ?_
                          intro h_c ext_c vs_c m_c hs_c hm_c
                          refine wp_join_group (ts := [])
                            (fun _ m_e => ∃ h_e ext_e vs_e,
                              ProbeSpState F0 hp h0 h_e ext_e vs_e ∧
                              (ProbeMem hp h_e ext_e vs_e ⋆ F hp h_e ⋆ R) m_e) ?_ ?_
                          · rintro _ ⟨⟩ m_e ⟨h_e, ext_e, vs_e, hs_e, hm_e⟩
                            rw [Blocks.get_here]
                            have hm_e' : (Eq (h_e.At hp) ⋆ array64 (hp - 2304#64) ext_e ⋆
                                ArrSet h_e probeArrs vs_e ⋆ swpSchedRegion h_e ⋆
                                F hp h_e ⋆ R) m_e := by
                              unfold ProbeMem at hm_e; framecalc using hm_e
                            clear hm_e
                            sym =>
                              fsteps_nogrp
                              · ftactic => {
                                  rename_i m_s2 hm_s2
                                  let h_f := h_e.set_probing h0.probing
                                  have hfr_e : DenseHdrFrame h_e h_f :=
                                    denseHdrFrame_set_probing h_e h0.probing
                                  have hm_f : (ProbeMem hp h_f ext_e vs_e ⋆ F hp h_f ⋆ R) m_s2 :=
                                    probeMem_set_hdr_of_frame hF hfr_e hm_s2
                                  clear hm_s2 hm_e'
                                  have hs_f := probeSpState_set_probing h0.probing hs_e
                                  exact wp_probe_finish_ret1 deps.setWm (by decide) hQ hs_f hm_f
                                    rfl rfl rfl rfl rfl
                                }
                          · intro J_e hJ_e
                            have hm_c' : (Eq (h_c.At hp) ⋆ array64 (hp - 2304#64) ext_c ⋆
                                ArrSet h_c probeArrs vs_c ⋆ swpSchedRegion h_c ⋆
                                F hp h_c ⋆ R) m_c := by
                              unfold ProbeMem at hm_c; framecalc using hm_c
                            sym =>
                              fsteps_nogrp
                              · ftactic => {
                                  clear hm_c'
                                  exact ⟨h_c, ext_c, vs_c, hs_c, hm_c⟩
                                }
                              · ftactic => {
                                  refine wp_call_of_spec _ _ ?_
                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                  apply deps.nlogpown
                                  intro _
                                  sym => fsteps_nogrp; ftactic => {
                                    refine wp_call_of_spec _ _ ?_
                                    dsimp only [LeanQbe.T.vals, Arg.val]
                                    apply deps.f64Mul
                                    intro _
                                    sym => fsteps_nogrp; ftactic => {
                                      refine wp_call_of_spec _ _ ?_
                                      dsimp only [LeanQbe.T.vals, Arg.val]
                                      apply deps.f64ToU64
                                      intro _
                                      sym => fsteps_nogrp; ftactic => {
                                        refine wp_call_of_spec _ _ ?_
                                        dsimp only [LeanQbe.T.vals, Arg.val]
                                        apply deps.scaleDeltaProbe
                                        refine ⟨h_c, ext_c, vs_c, R, hs_c.m6, hs_c.bounds,
                                          hs_c.lens, hm_c, ?_⟩
                                        intro d_p
                                        sym => fsteps_nogrp; ftactic => {
                                          rename_i m_s3 hm_s3
                                          let h_p := h_c.set_probe_limit (h_c.conflicts + d_p)
                                          have hfr_p : DenseHdrFrame h_c h_p :=
                                            denseHdrFrame_set_probe_limit h_c (h_c.conflicts + d_p)
                                          have hm_p :
                                              (ProbeMem hp h_p ext_c vs_c ⋆ F hp h_p ⋆ R) m_s3 :=
                                            probeMem_set_hdr_of_frame hF hfr_p hm_s3
                                          clear hm_s3 hm_c' hm_c
                                          have hs_p :=
                                            probeSpState_set_probe_limit (h_c.conflicts + d_p) hs_c
                                          exact ⟨h_p, ext_c, vs_c, hs_p, hm_p⟩
                                        }
                                      }
                                    }
                                  }
                                }
                        · intro J_fl hJ_fl
                          have hm_t' : (Eq (h_t.At hp) ⋆ array64 (hp - 2304#64) ext_t ⋆
                              ArrSet h_t probeArrs vs_t ⋆ swpSchedRegion h_t ⋆
                              F hp h_t ⋆ R) m_t := by
                            unfold ProbeMem at hm_t; framecalc using hm_t
                          sym =>
                            fsteps_nogrp
                            · ftactic => {
                                refine wp_join0 (fun m_j => m_j = m_t) ?_ ?_
                                · intro _ m_j hm_j
                                  rcases hm_j.symm with rfl
                                  rw [Blocks.get_here]
                                  clear hm_t'
                                  refine wp_probe_flushTrail deps.flushTrail hs_t hm_t rfl ?_
                                  intro r_ft h_ft ext_ft vs_ft m_ft hm6_ft hcfg_ft hb_ft hl_ft
                                    hfl_ft hr_ft h20_ft hsp_ft _ hm_ft
                                  have hm_ft' : (Eq (h_ft.At hp) ⋆ array64 (hp - 2304#64) ext_ft ⋆
                                      ArrSet h_ft probeArrs vs_ft ⋆ swpSchedRegion h_ft ⋆
                                      F hp h_ft ⋆ R) m_ft := by
                                    unfold ProbeMem at hm_ft; framecalc using hm_ft
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => {
                                        rename_i m_sft hm_sft
                                        let h_fin := h_ft.set_probing h0.probing
                                        have hfr_ft := denseHdrFrame_set_probing h_ft h0.probing
                                        have hm_fin := probeMem_set_hdr_of_frame hF hfr_ft hm_sft
                                        clear hm_sft hm_ft' hm_ft
                                        exact wp_probe_finish_ret20_setProbing deps.setWm
                                          (by decide) hQ hm6_ft hcfg_ft hb_ft hl_ft
                                          hfl_ft (h20_ft (by assumption))
                                          hm_fin rfl rfl rfl rfl rfl
                                      }
                                    · ftactic => {
                                        clear hm_ft'
                                        exact ⟨h_ft, ext_ft, vs_ft,
                                          ⟨hm6_ft, hcfg_ft, hb_ft, hl_ft,
                                            hsp_ft (by assumption), hfl_ft⟩,
                                          hm_ft⟩
                                      }
                                · intro J_ft hJ_ft
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => { clear hm_t'; exact rfl }
                                    · ftactic => { clear hm_t'; exact rfl }
                                    · ftactic => {
                                        clear hm_t'
                                        exact ⟨h_t, ext_t, vs_t, hs_t, hm_t⟩
                                      }
                              }
                            · ftactic => {
                                clear hm_t'
                                exact ⟨h_t, ext_t, vs_t, hs_t, hm_t⟩
                              }
                            · ftactic => {
                                clear hm_t'
                                exact ⟨h_t, ext_t, vs_t, hs_t, hm_t⟩
                              }
                      · intro J_t hJ_t
                        sym =>
                          fsteps_nogrp
                          · ftactic => {
                              have hinit : initial = true := by assumption
                              have hres := hInit hinit dt h2 ext1 vs_d m_s J_t hs2 hm2 hJ_t
                              subst hinit; exact hres
                            }
                          · ftactic => {
                              have hinit : initial = false := by assumption
                              have hres := hLoop hinit dt h2 ext1 vs_d m_s J_t hs2 hm2 hJ_t
                              subst hinit; exact hres
                            }
                  }
              }
        · intro J_en hJ_en
          have hm_p0_unp : (Eq (h_p0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
              ArrSet h_p0 probeArrs vs0 ⋆ swpSchedRegion h_p0 ⋆ F hp h_p0 ⋆ R) m_p0 := by
            unfold ProbeMem at hm_p0'; framecalc using hm_p0'
          refine wp_join0 (fun m_j => m_j = m_p0) ?_ ?_
          · intro _ m_j hm_j
            rcases hm_j.symm with rfl
            rw [Blocks.get_here]
            clear hm_p0_unp
            refine wp_probe_flushTrail deps.flushTrail hs_p0 hm_p0' rfl ?_
            intro r_ft h_ft ext_ft vs_ft m_ft hm6_ft hcfg_ft hb_ft hl_ft hfl_ft
              hr_ft h20_ft hsp_ft _hpr_ft hm_ft
            have hm_ft' : (Eq (h_ft.At hp) ⋆ array64 (hp - 2304#64) ext_ft ⋆
                ArrSet h_ft probeArrs vs_ft ⋆ swpSchedRegion h_ft ⋆ F hp h_ft ⋆ R) m_ft := by
              unfold ProbeMem at hm_ft; framecalc using hm_ft
            sym =>
              fsteps_nogrp
              · ftactic => {
                  rename_i m_s0 hm_s0
                  let h_fin := h_ft.set_probing h0.probing
                  have hfr_ft := denseHdrFrame_set_probing h_ft h0.probing
                  have hm_fin := probeMem_set_hdr_of_frame hF hfr_ft hm_s0
                  clear hm_s0 hm_ft' hm_ft
                  have hb_fin : ProbeHdrBounds h_fin :=
                    { dense :=
                        { max_vars_lt := hb_ft.dense.max_vars_lt
                          arena_cap_lt := hb_ft.dense.arena_cap_lt
                          wcap_lt := hb_ft.dense.wcap_lt
                          cur_vars_le := hb_ft.dense.cur_vars_le
                          arena_len_le := hb_ft.dense.arena_len_le
                          wlen_le := hb_ft.dense.wlen_le
                          trail_end_le := hb_ft.dense.trail_end_le
                          propagated_le := hb_ft.dense.propagated_le }
                      caps := ⟨hb_ft.caps.delayed_cap_lt, hb_ft.caps.scratch_cap_lt⟩
                      tmp_len_le := hb_ft.tmp_len_le
                      min_clr_len_le := hb_ft.min_clr_len_le
                      extend_cap_lt := hb_ft.extend_cap_lt
                      red_cap_lt := hb_ft.red_cap_lt
                      extend_len_le := hb_ft.extend_len_le }
                  exact hQ 20#64 h_fin ext_ft vs_ft m_s0 hm6_ft hcfg_ft hb_fin
                    (fun a ha => hl_ft a ha) hfl_ft (Or.inr rfl)
                    (fun _ => h20_ft (by assumption)) (fun h => by cases h) hm_fin
                }
              · ftactic => {
                  clear hm_ft'
                  exact ⟨h_ft, ext_ft, vs_ft,
                    ⟨hm6_ft, hcfg_ft, hb_ft, hl_ft, hsp_ft (by assumption), hfl_ft⟩, hm_ft⟩
                }
          · intro J_f0 hJ_f0
            sym =>
              fsteps_nogrp
              · ftactic => { clear hm_p0_unp; exact rfl }
              · ftactic => { clear hm_p0_unp; exact rfl }
              · ftactic => { clear hm_p0_unp; exact rfl }
              · ftactic => {
                  clear hm_p0_unp
                  exact ⟨h_p0, ext0, vs0, hs_p0, hm_p0'⟩
                }
      }

end LeanQbe.T.Examples.Kissat.Proofs.Probe
