/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2DoNtt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrBmacCbd
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Streaming Abstraction & `LOAD`/`STORE`/`NTT`/`POLY_OP` Commands (`Core2CmdLoadStoreNtt`)

1. **`Core2StreamExec` (Zero-Kraken-TCB Pure `BioIsa` Streaming Judgment):**
   Composes Core 2 `CoreIoExec 2` bursts (all `Core2SafeOps`: zero `FIFO3`, zero `x28`/`x29`)
   with peer/host FIFO pushes into `FIFO{0,1,2}` and host drains from `FIFO2`, lifting directly
   to `BioIsa.BioSystemSteps` at realistic hardware depth `≤ 1 < bioFifoDepth` (`9`) while
   preserving `FIFO3`, `eventBits`, `Core2ImemLoaded`, and exact Core 2 PC traces.
2. **`.Lpost_canon_chk` (`0x588 → 0x070`) & `.Lcmd_ntt` (`0x17c → 0x070`):**
   Forward NTT on `POLY{0,1}` + optional canonical Plantard `scale_1` (`< 3329`), matching
   `BoringSsl.Ref.MlKem768.ntt`.
3. **`.Lcmd_poly_op` (`0x708 → 0x070`/`0x06c`):**
   `POLY0 := (POLY0 + POLY1) mod q`, `POLY0 := (POLY1 - POLY0) mod q` (canonical `< 3329`),
   and `.Lpop_flag` emitting `ek_bad` (`12(sp)`) to `FIFO2`.
4. **`.Lcmd_load` (`0x13c → 0x070`) & `.Lcmd_store` (`0x160 → 0x06c`):**
   128-word streaming FIFO↔SRAM transfers with per-word `CoreIoExec 2` and full `Core2StreamExec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Composable `Core2StreamExec` (Pure `BioIsa`, Depth-Safe `≤ 1 < bioFifoDepth`) -/

/-- Pure `BioIsa` streaming execution of Core 2 interleaved with external peer/host pushes to
`FIFO{0,1,2}` (strictly `≠ FIFO3`) and host drains from `FIFO2`. Tracks exact external
inputs pushed (`inFed`), outputs drained (`outDrained`), Core 2 IO ops (`ops`), and exact
Core 2 PC trace (`pcs`). -/
inductive Core2StreamExec :
    BioCoreState → BioSharedState → BioCoreState → BioSharedState →
    List (FifoId × BitVec 32) → List (BitVec 32) → List BioIoOp → List (BitVec 32) → Prop where
  | refl (c : BioCoreState) (sh : BioSharedState) :
      Core2StreamExec c sh c sh [] [] [] []
  | coreBurst {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
      {ops : List BioIoOp} {pcs : List (BitVec 32)}
      (hex : ∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 2 c₀ sh₀ clks c₁ sh₁ ops pcs)
      (hsafe : Core2SafeOps ops) :
      Core2StreamExec c₀ sh₀ c₁ sh₁ [] [] ops pcs
  | peerPush {c : BioCoreState} {sh : BioSharedState} {fid : FifoId} {v : BitVec 32}
      (hne3 : fid ≠ ⟨3, by decide⟩)
      (hlen : (sh.fifos.get fid).entries.length < bioFifoDepth) :
      Core2StreamExec c sh c
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
        [(fid, v)] [] [] []
  | hostDrain2 {c : BioCoreState} {sh : BioSharedState} {v : BitVec 32} {rest : List (BitVec 32)}
      (hent : (sh.fifos.get ⟨2, by decide⟩).entries = v :: rest) :
      Core2StreamExec c sh c
        { sh with fifos := sh.fifos.set ⟨2, by decide⟩ ((sh.fifos.get ⟨2, by decide⟩).pop.2) }
        [] [v] [] []
  | trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
      {in₁ in₂ : List (FifoId × BitVec 32)} {out₁ out₂ : List (BitVec 32)}
      {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
      (h₁ : Core2StreamExec c₀ sh₀ c₁ sh₁ in₁ out₁ ops₁ pcs₁)
      (h₂ : Core2StreamExec c₁ sh₁ c₂ sh₂ in₂ out₂ ops₂ pcs₂) :
      Core2StreamExec c₀ sh₀ c₂ sh₂ (in₁ ++ in₂) (out₁ ++ out₂) (ops₁ ++ ops₂) (pcs₁ ++ pcs₂)

theorem Core2StreamExec.safeOps {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : Core2StreamExec c₀ sh₀ c₁ sh₁ inF outF ops pcs) : Core2SafeOps ops := by
  induction h with
  | refl _ _ => exact core2SafeOps_nil
  | coreBurst _ hs => exact hs
  | peerPush _ _ => exact core2SafeOps_nil
  | hostDrain2 _ => exact core2SafeOps_nil
  | trans _ _ ih₁ ih₂ => exact core2SafeOps_append ih₁ ih₂

theorem Core2StreamExec.preserves_fifo3_events {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : Core2StreamExec c₀ sh₀ c₁ sh₁ inF outF ops pcs) :
    sh₁.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ ∧
    sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  induction h with
  | refl _ _ => exact ⟨rfl, rfl, rfl⟩
  | coreBurst hex hsafe =>
    rename_i c₀ c₁ sh₀ sh₁ ops pcs
    have h0 := hex (List.replicate pcs.length 0#30) List.length_replicate
    have ⟨hf, he⟩ := coreIoExec_fifo3_events_of_safe h0 hsafe
    have hfe : ∀ (sh : BioSharedState) (os : List BioIoOp),
        (applyBioIoOps sh os).fifoEvents = sh.fifoEvents := by
      intro sh os; induction os generalizing sh with
      | nil => rfl
      | cons o rest iho =>
        change (applyBioIoOps (applyBioIoOp sh o) rest).fifoEvents = sh.fifoEvents
        rw [iho]; cases o <;> rfl
    exact ⟨hf, he, h0.comm_eq.2.2.1.trans (hfe sh₀ ops)⟩
  | peerPush hne3 _ =>
    exact ⟨Vec4.get_set_of_ne _ hne3 _, rfl, rfl⟩
  | hostDrain2 _ =>
    exact ⟨Vec4.get_set_of_ne _ (by decide : (⟨2, by decide⟩ : FifoId) ≠ ⟨3, by decide⟩) _, rfl,
                                      rfl⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨ih₂.1.trans ih₁.1, ih₂.2.1.trans ih₁.2.1, ih₂.2.2.trans ih₁.2.2⟩

theorem vec4_ext {α : Type} {u v : Vec4 α} (h : ∀ i : Fin 4, u.get i = v.get i) : u = v := by
  rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩
  have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩; have h3 := h ⟨3, by decide⟩
  simp only [Vec4.get] at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

private theorem vec4_set_get_self {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases v with ⟨a, b, c, d⟩; rcases i with ⟨n, hn⟩
  have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases v with ⟨x0, x1, x2, x3⟩; rcases i with ⟨n, hn⟩
  have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem Core2StreamExec.to_bioSystemSteps {sys : BioSystem} {c₁ : BioCoreState}
    {sh₁ : BioSharedState} {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get ⟨2, by decide⟩ = true)
    (h : Core2StreamExec (sys.cores.get ⟨2, by decide⟩) sys.shared c₁ sh₁ inF outF ops pcs) :
    ∃ evs : List BioEvent,
      BioSystemSteps evs sys
        { sys with cores := sys.cores.set ⟨2, by decide⟩ c₁, shared := sh₁ } := by
  suffices hGen : ∀ (c₀ c₁ : BioCoreState) (sh₀ sh₁ : BioSharedState) inF outF ops pcs,
      Core2StreamExec c₀ sh₀ c₁ sh₁ inF outF ops pcs →
      ∀ s : BioSystem, s.coreEnabled.get ⟨2, by decide⟩ = true →
        s.cores.get ⟨2, by decide⟩ = c₀ → s.shared = sh₀ →
        ∃ evs : List BioEvent, BioSystemSteps evs s
          { s with cores := s.cores.set ⟨2, by decide⟩ c₁, shared := sh₁ } from
    hGen _ _ _ _ _ _ _ _ h sys hen rfl rfl
  intro c₀ c₁ sh₀ sh₁ inF outF ops pcs h
  induction h with
  | refl c sh =>
    intro s _ hcg hsh
    refine ⟨[], ?_⟩
    have hEq : { s with cores := s.cores.set ⟨2, by decide⟩ c, shared := sh } = s := by
      cases s; simp only [BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact vec4_set_get_self _ _, trivial, trivial, hsh.symm⟩
    rw [hEq]; exact BioSystemSteps.nil _
  | @coreBurst c₀ c₁ sh₀ sh₁ ops pcs hex _ =>
    intro s henS hcg hsh
    let clks := List.replicate pcs.length 0#30
    have hrun : Bio.Verify.CoreRefines.bioCoreSteps ⟨2, by decide⟩ c₀ sh₀ (nonQuantumEnvs clks) =
        (c₁, sh₁) := (hex clks List.length_replicate).run_eq
    have hl := bioSystemSteps_coreRun_lift s ⟨2, by decide⟩ clks henS
    rw [hcg, hsh, hrun] at hl
    exact ⟨clks.map fun clk => .coreStep ⟨2, by decide⟩ clk, hl⟩
  | @peerPush c sh fid v _ _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.pushFifo fid v)], ?_⟩
    have h1 : (stepSystem s (.host (.pushFifo fid v))).1 =
        { s with cores := s.cores.set ⟨2, by decide⟩ c,
                 shared := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) } } := by
      cases s; simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact (vec4_set_get_self _ _).symm, trivial, trivial, by subst hsh; rfl⟩
    exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
  | @hostDrain2 c sh v rest _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.popFifo ⟨2, by decide⟩)], ?_⟩
    have h1 : (stepSystem s (.host (.popFifo ⟨2, by decide⟩))).1 =
        { s with cores := s.cores.set ⟨2, by decide⟩ c,
                 shared := { sh with fifos := sh.fifos.set ⟨2, by decide⟩ ((sh.fifos.get ⟨2,
                                                                    by decide⟩).pop.2) } } := by
      cases s; simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact (vec4_set_get_self _ _).symm, trivial, trivial, by subst hsh; rfl⟩
    exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
  | @trans c₀ c₁ c₂ sh₀ sh₁ sh₂ in₁ in₂ out₁ out₂ ops₁ ops₂ pcs₁ pcs₂ _ _ ih₁ ih₂ =>
    intro s henS hcg hsh
    obtain ⟨evs₁, h₁⟩ := ih₁ s henS hcg hsh
    let sMid := { s with cores := s.cores.set ⟨2, by decide⟩ c₁, shared := sh₁ }
    obtain ⟨evs₂, h₂⟩ := ih₂ sMid henS (by dsimp only [sMid]; exact Vec4.get_set_same _ _ _) rfl
    have hEq : { sMid with cores := sMid.cores.set ⟨2, by decide⟩ c₂, shared := sh₂ } =
        { s with cores := s.cores.set ⟨2, by decide⟩ c₂, shared := sh₂ } := by
      dsimp only [sMid]
      exact congrArg (fun cs => { s with cores := cs, shared := sh₂ })
        (vec4_set_set_same s.cores ⟨2, by decide⟩ c₁ c₂)
    rw [hEq] at h₂
    have hApp : ∀ {e₁ e₂ s₀ s₁ s₂}, BioSystemSteps e₁ s₀ s₁ → BioSystemSteps e₂ s₁ s₂ →
        BioSystemSteps (e₁ ++ e₂) s₀ s₂ := by
      intro e₁ e₂ s₀ s₁ s₂ ha hb
      induction ha with
      | nil _ => exact hb
      | cons hstep _ iha => exact BioSystemSteps.cons hstep (iha hb)
    exact ⟨evs₁ ++ evs₂, hApp h₁ h₂⟩

theorem core2StreamExec_loop {n : Nat}
    {Inv : Nat → BioCoreState → BioSharedState → Prop}
    {inF : Nat → List (FifoId × BitVec 32)} {outF : Nat → List (BitVec 32)}
    {opsF : Nat → List BioIoOp} {pcsF : Nat → List (BitVec 32)}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hInit : Inv 0 c₀ sh₀)
    (hStep : ∀ k < n, ∀ c sh, Inv k c sh →
      ∃ c' sh', Inv (k + 1) c' sh' ∧
        Core2StreamExec c sh c' sh' (inF k) (outF k) (opsF k) (pcsF k)) :
    ∃ cF shF, Inv n cF shF ∧
      Core2StreamExec c₀ sh₀ cF shF
        ((List.range n).map inF).flatten
        ((List.range n).map outF).flatten
        ((List.range n).map opsF).flatten
        ((List.range n).map pcsF).flatten := by
  induction n with
  | zero => exact ⟨c₀, sh₀, hInit, Core2StreamExec.refl c₀ sh₀⟩
  | succ m ih =>
    obtain ⟨cM, shM, hInvM, hRunM⟩ := ih (fun k hk => hStep k (by omega))
    obtain ⟨cF, shF, hInvF, hStepM⟩ := hStep m (Nat.lt_succ_self m) cM shM hInvM
    refine ⟨cF, shF, hInvF, ?_⟩
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact hRunM.trans hStepM

/-! ## 2. `.Lpost_canon_chk` (`0x588 → 0x070`) & `.Lcmd_ntt` (`0x17c → 0x070`) -/

/-- Exact secret-independent leakage trace of `.Lpost_canon_chk` (`0x588 → 0x070`). -/
noncomputable def c2PostCanonChkLeak (buf canon : Bool) : LeakTrace 32 :=
  if canon then
    [ .fetch 0x588#32 4, .branch false, .fetch 0x58c#32 2, .load 0x09f8#32 .W32
    , .fetch 0x58e#32 2, .load 0x09f0#32 .W32, .fetch 0x590#32 2, .load 0x075c#32 .W32
    , .fetch 0x592#32 2, .jump ] ++
    c2ScalePolyLeak buf 0x594#32 ++
    [ .fetch 0x594#32 4, .jump ]
  else
    [ .fetch 0x588#32 4, .branch true ]

theorem c2PostCanonChkLeak_safe (buf canon : Bool) :
    C2LeakSafe (c2PostCanonChkLeak buf canon) := by
  cases canon
  · simp only [c2PostCanonChkLeak, Bool.false_eq_true, ↓reduceIte]
    exact c2LeakSafe_check_events _ (by decide +kernel)
  · simp only [c2PostCanonChkLeak, ↓reduceIte]
    exact c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
      (c2ScalePolyLeak_safe buf 0x594#32)) (c2LeakSafe_check_events _ (by decide +kernel))

/-- Functional stack update of optional `scale_1` (`w[1] = 0x0013afb8`) on buffer `buf`. -/
noncomputable def swarCanonBufStack (buf canon : Bool) (st : Fin 392 → BitVec 32) :
    Fin 392 → BitVec 32 :=
  if canon then
    fun i =>
      if polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128 then
        swarPlantardWord (st i) 0x0013afb8#32
      else st i
  else st

/-- **`.Lpost_canon_chk` (`0x588 → 0x070`) `C2Reach` Spec:** if `canon = true` (`x13 ≠ 0`),
Plantard-reduces every word of buffer `buf` (`st[6] = polyBufAddr buf`) with `w[1] =
  makePlantardZu 1`
to canonical `< 3329`, preserving `PolyModEq` and all other stack slots. -/
theorem c2_post_canon_chk_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {buf canon : Bool}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx13 : (regs.get .x13 == 0#32) = !canon)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst6 : st ⟨6, by decide⟩ = polyBufAddr buf) :
    let st' := swarCanonBufStack buf canon st
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x588⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x070⟩ (c2PostCanonChkLeak buf canon) ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 := by
  have hbeq : (regs.get .x13 == regs.get .x0) = !canon := by rw [RegFile.get_x0]; exact hx13
  cases canon
  · have s0 := c2_step_branch (d := ⟨regs, mkCore2Mem st, csrs⟩) (tgt := 0x070) (taken := true)
      (by decide) (by decide) (by decide)
      (c2_fd 0x588 4 ⟨.BEQ .x13 .x0 (.int64 (-1304))⟩ (by decide +kernel))
      (Or.inl ⟨.x13, .x0, rfl, hbeq⟩) (by decide)
    exact ⟨regs, s0, hx2, hx3⟩
  · have s0 := c2_step_branch (d := ⟨regs, mkCore2Mem st, csrs⟩) (tgt := 0x070) (taken := false)
      (by decide) (by decide) (by decide)
      (c2_fd 0x588 4 ⟨.BEQ .x13 .x0 (.int64 (-1304))⟩ (by decide +kernel))
      (Or.inl ⟨.x13, .x0, rfl, hbeq⟩) (by decide)
    have s1 := c2_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨6, by decide⟩)
      (by decide +kernel) (c2_fd 0x58c 2 ⟨.LW .x10
        { base := .x2, offset := .int64 24 }⟩ (by decide +kernel))
      (by rw [hx2]; decide)
    rw [hst6] at s1
    let r1 := regs.set .x10 (polyBufAddr buf)
    have s2 := c2_step_lw_stack (regs := r1) (st := st) (csrs := csrs) (idx := ⟨4, by decide⟩)
      (by decide +kernel) (c2_fd 0x58e 2 ⟨.LW .x11
        { base := .x2, offset := .int64 16 }⟩ (by decide +kernel))
      (by rw [RegFile.get_set_of_ne _ (by decide), hx2]; decide)
    rw [hst4] at s2
    let r2 := r1.set .x11 0x0758#32
    have hro1 : core2RodataWords.getD 1 0#32 = 0x0013afb8#32 := by decide
    have s3 := c2_step_lw_rodata (regs := r2) (st := st) (csrs := csrs) (idx := ⟨1, by decide⟩)
      (by decide +kernel) (c2_fd 0x590 2 ⟨.LW .x11
        { base := .x11, offset := .int64 4 }⟩ (by decide +kernel))
      (by rw [RegFile.get_set_same _ (by decide)]; decide)
    rw [hro1] at s3
    let r3 := r2.set .x11 0x0013afb8#32
    have s4 := c2_step_jal (d := ⟨r3, mkCore2Mem st, csrs⟩) (tgt := 0x108) (by decide) (by decide)
      (by decide +kernel) (c2_fd 0x592 2 ⟨.JAL .x1 (.int64 (-1162))⟩ (by decide +kernel))
            (by decide +kernel)
    let r4 := r3.set .x1 0x594#32
    obtain ⟨r5, hSc, hScP⟩ := c2_scale_poly_spec (regs := r4) (st := st) (csrs := csrs)
      (buf := buf) (zu := 0x0013afb8#32) (ra := 0x594#32)
      (RegFile.get_set_same _ (by decide) _) (by decide)
      (by dsimp only [r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
          exact hx3)
      (by dsimp only [r4, r3, r2]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
          exact RegFile.get_set_same _ (by decide) _)
      (by dsimp only [r4]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
    have s5 := c2_step_jal (d := ⟨r5, mkCore2Mem (swarCanonBufStack buf true st), csrs⟩)
      (tgt := 0x070) (by decide) (by decide) (by decide)
      (c2_fd 0x594 4 ⟨.JAL .x0 (.int64 (-1316))⟩ (by decide +kernel)) (by decide +kernel)
    rw [RegFile.set_x0] at s5
    have hAll := (((((s0.trans s1).trans s2).trans s3).trans s4).trans hSc).trans s5
    have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
    refine ⟨r5, hCast hAll (by
      simp only [c2PostCanonChkLeak, ↓reduceIte, List.cons_append, List.nil_append,
        show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨6,
          by decide⟩ : Fin 392).val)) = 0x09f8#32 by decide,
        show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨4,
          by decide⟩ : Fin 392).val)) = 0x09f0#32 by decide,
        show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨1,
          by decide⟩ : Fin 90).val)) = 0x075c#32 by decide]),
      ?_, ?_⟩
    · rw [hScP .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
      exact hx2
    · rw [hScP .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
      exact hx3

theorem swarCanonBufStack_sound (buf canon : Bool) (st : Fin 392 → BitVec 32) :
    let st' := swarCanonBufStack buf canon st
    (∀ i : Fin 392, ¬ (polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) →
      st' i = st i) ∧
    PolyModEq (c2Poly st' buf) (c2Poly st buf) ∧
    (canon = true →
      ∀ (i : Nat) (hi : i < 128),
        let w := st' ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        swarLo16 w.toNat < mlkemQ ∧ swarHi16 w.toNat < mlkemQ) := by
  cases canon
  · exact ⟨fun _ _ => rfl, polyModEq_refl _, fun h => nomatch h⟩
  · have h1Eq : (0x0013afb8#32 : BitVec 32).toNat = makePlantardZu mlkemQ mlkemQInv32 1 := by decide
    have hWord : ∀ w : BitVec 32,
        swarLo16 (swarPlantardWord w 0x0013afb8#32).toNat = swarLo16 w.toNat % mlkemQ ∧
        swarHi16 (swarPlantardWord w 0x0013afb8#32).toNat = swarHi16 w.toNat % mlkemQ := fun w => by
      have hpl := swarPlantardWord_lanes w 0x0013afb8#32
      have hloLt : swarLo16 w.toNat ≤ 1290167 := by unfold swarLo16; omega
      have hhiLt : swarHi16 w.toNat ≤ 1290167 := by unfold swarHi16; omega
      rw [hpl.1, hpl.2, h1Eq, (mlkem_plantardU_exact _ 1 hloLt).1,
        (mlkem_plantardU_exact _ 1 hhiLt).1, Nat.mul_one, Nat.mul_one]
      exact ⟨rfl, rfl⟩
    refine ⟨fun i hi => by simp only [swarCanonBufStack, ↓reduceIte]
                           rw [ite_eq_right hi], fun idx hidx => ?_,
      fun _ i hi => ?_⟩
    · have hw : idx / 2 < 128 := by dsimp only [mlkemN] at hidx; omega
      dsimp only [c2Poly]
      rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx,
        c2PolyWords_getD _ buf hw, c2PolyWords_getD _ buf hw]
      change (if idx % 2 = 0 then swarLo16 (swarCanonBufStack buf true st ⟨polyBufWordOff buf +
        idx / 2, _⟩).toNat
        else swarHi16 (swarCanonBufStack buf true st ⟨polyBufWordOff buf + idx / 2,
          _⟩).toNat) % mlkemQ = _
      have hW0 : swarCanonBufStack buf true st ⟨polyBufWordOff buf + idx / 2,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ =
          swarPlantardWord (st ⟨polyBufWordOff buf + idx / 2,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true,
               ↓reduceIte] <;> omega⟩) 0x0013afb8#32 := by
        simp only [swarCanonBufStack, ↓reduceIte]; rw [ite_eq_left (by omega)]
      rw [hW0]
      have hW := hWord (st ⟨polyBufWordOff buf + idx / 2, by
        cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩)
      by_cases he : idx % 2 = 0
      · simp only [he, ↓reduceIte]; rw [hW.1, Nat.mod_mod]
      · simp only [he, ↓reduceIte]; rw [hW.2, Nat.mod_mod]
    · have hW0 : swarCanonBufStack buf true st ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ =
          swarPlantardWord (st ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true,
               ↓reduceIte] <;> omega⟩) 0x0013afb8#32 := by
        simp only [swarCanonBufStack, ↓reduceIte]; rw [ite_eq_left (by omega)]
      dsimp only; rw [hW0]
      have hW := hWord (st ⟨polyBufWordOff buf + i, by
        cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩)
      rw [hW.1, hW.2]; exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

/-- Exact secret-independent leakage trace of `.Lcmd_ntt` (`0x17c → 0x070`). -/
noncomputable def c2CmdNttLeak (buf canon : Bool) : LeakTrace 32 :=
  [ .fetch 0x17c#32 4, .fetch 0x180#32 4, .jump ] ++
  c2GetBufPtrLeak buf 0x184#32 ++
  [ .fetch 0x184#32 4, .store 0x09f8#32 .W32, .fetch 0x188#32 2, .jump ] ++
  c2DoNttLeak buf 0x18a#32 ++
  [ .fetch 0x18a#32 2, .load 0x09fc#32 .W32, .fetch 0x18c#32 4, .fetch 0x190#32 4, .jump ] ++
  c2PostCanonChkLeak buf canon

theorem c2CmdNttLeak_safe (buf canon : Bool) : C2LeakSafe (c2CmdNttLeak buf canon) :=
  c2LeakSafe_append
    (c2LeakSafe_append
      (c2LeakSafe_append
        (c2LeakSafe_append
          (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
            (c2GetBufPtrLeak_safe buf 0x184#32))
          (c2LeakSafe_check_events _ (by decide +kernel)))
        (c2DoNttLeak_safe buf 0x18a#32))
      (c2LeakSafe_check_events _ (by decide +kernel)))
    (c2PostCanonChkLeak_safe buf canon)

/-- Full `.Lcmd_ntt` stack update (`buf = (arg &&& 1 != 0)`, `canon = (arg &&& 2 != 0)`). -/
noncomputable def swarCmdNttStack (buf canon : Bool) (st : Fin 392 → BitVec 32) :
    Fin 392 → BitVec 32 :=
  swarCanonBufStack buf canon (swarDoNttStack buf 0x18a#32 (c2StackSet st ⟨6,
    by decide⟩ (polyBufAddr buf)))

/-- **Full `.Lcmd_ntt` (`0x17c → 0x070`) `C2Reach` + Exact `ntt` + CT Spec:**
Executes `do_ntt` on `POLY{0,1}` (`buf`) plus optional `scale_1` (`canon`), producing output
congruent to `BoringSsl.Ref.MlKem768.ntt (c2Poly st buf)` mod `3329` — and exact equality
`c2Poly st' buf = ntt (c2Poly st buf)` whenever `canon = true`! -/
theorem c2_cmd_ntt_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {arg : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx12 : regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst7 : st ⟨7, by decide⟩ = arg)
    (hIn : ∀ (i : Nat) (hi : i < 128),
      let buf := (arg &&& 1#32) != 0#32
      let w := st ⟨polyBufWordOff buf + i,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332) :
    let buf := (arg &&& 1#32) != 0#32
    let canon := (arg &&& 2#32) != 0#32
    let st' := swarCmdNttStack buf canon st
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x17c⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x070⟩ (c2CmdNttLeak buf canon) ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      (∀ i : Fin 392, i.val ≠ 1 → i.val ≠ 6 →
        ¬ (polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) → st' i = st i) ∧
      PolyModEq (c2Poly st' buf) (ntt (c2Poly st buf)) ∧
      (canon = true → c2Poly st' buf = ntt (c2Poly st buf)) := by
  let buf := (arg &&& 1#32) != 0#32
  let canon := (arg &&& 2#32) != 0#32
  have s0 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x10) (v := arg &&& 1#32)
    (by decide) (c2_fd 0x17c 4 ⟨.ANDI .x10 .x12 (.int64 1)⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 1, rfl, by rw [hx12]; rfl⟩)))))
  let r1 := regs.set .x10 (arg &&& 1#32)
  have s1 := c2_step_jal (d := ⟨r1, mkCore2Mem st, csrs⟩) (tgt := 0x0e4) (by decide) (by decide)
    (by decide) (c2_fd 0x180 4 ⟨.JAL .x26 (.int64 (-156))⟩ (by decide)) (by decide)
  let r2 := r1.set .x26 0x184#32
  have h10Eq : r2.get .x10 = if buf then 1#32 else 0#32 := by
    dsimp only [r2, r1, buf]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    have hBit : (arg &&& 1#32).toNat < 2 := by wnf_omega
    by_cases h0 : arg &&& 1#32 = 0#32
    · simp [h0]
    · have h1 : arg &&& 1#32 = 1#32 := by
        apply BitVec.eq_of_toNat_eq; have hne : (arg &&& 1#32).toNat ≠ 0 := by
          intro hz; exact h0 (BitVec.eq_of_toNat_eq hz)
        simp only [BitVec.toNat_ofNat]; omega
      simp [h1]
  have s2 := c2_get_buf_ptr_spec (regs := r2) (st := st) (csrs := csrs) (buf := buf) (ra :=
    0x184#32)
    (by dsimp only [r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact hx2)
    h10Eq (RegFile.get_set_same _ (by decide) _) (by decide)
  let r3 := r2.set .x10 (polyBufAddr buf)
  have s3 := c2_step_sw_stack (regs := r3) (st := st) (csrs := csrs) (idx := ⟨6, by decide⟩)
    (by decide) (c2_fd 0x184 4 ⟨.SW .x10 { base := .x2, offset := .int64 24 }⟩ (by decide))
    (by dsimp only [r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
        rw [hx2]; decide)
  rw [RegFile.get_set_same _ (by decide)] at s3
  let st1 := c2StackSet st ⟨6, by decide⟩ (polyBufAddr buf)
  have s4 := c2_step_jal (d := ⟨r3, mkCore2Mem st1, csrs⟩) (tgt := 0x194) (by decide) (by decide)
    (by decide) (c2_fd 0x188 2 ⟨.JAL .x1 (.int64 12)⟩ (by decide)) (by decide)
  let r4 := r3.set .x1 0x18a#32
  have hBaseGe : 8 ≤ polyBufWordOff buf :=
    (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  have hst1_4 : st1 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st1]; rw [c2StackSet_ne _ (by decide), hst4]
  have hst1_buf : ∀ i : Fin 392, polyBufWordOff buf ≤ i.val → st1 i = st i := fun i hi =>
    c2StackSet_ne st (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega) _
  have hIn1 : ∀ (i : Nat) (hi : i < 128),
      let w := st1 ⟨polyBufWordOff buf + i,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332 := fun i hi => by
    have h0 := hIn i hi
    dsimp only at h0 ⊢
    rw [hst1_buf _ (by dsimp only; omega)]; exact h0
  obtain ⟨r5, hNttR, _, h5_2, h5_3, _, hst2_4, hst2Out, _, hNttMod⟩ :=
    c2_do_ntt_spec (regs := r4) (st := st1) (csrs := csrs) (buf := buf) (ra := 0x18a#32)
      (by decide) (RegFile.get_set_same _ (by decide) _)
      (by dsimp only [r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
          exact hx2)
      (by dsimp only [r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
          exact hx3)
      (by dsimp only [r4]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
      hst1_4 hIn1
  let st2 := swarDoNttStack buf 0x18a#32 st1
  have hst2_6 : st2 ⟨6, by decide⟩ = polyBufAddr buf := by
    dsimp only [st2, swarDoNttStack]
    have h6 : (List.foldl (fun acc L => swarNttLayerUpdate buf L acc)
        (swarNttBiasUpdate buf (c2StackSet (c2StackSet st1 ⟨1, by decide⟩ 0x18a#32) ⟨6,
                                                                    by decide⟩ (polyBufAddr buf)))
        (List.range 7)) ⟨6, by decide⟩ = polyBufAddr buf := by
      -- Since `swarDoNttStack` preserves `st1[6]` or sets it to `polyBufAddr buf`
      have hOut := hst2Out ⟨7, by decide⟩ (by decide) (by decide) (by dsimp only; omega)
      -- Use direct preservation of slot 6 by `swarNttLayerUpdate` & `swarNttBiasUpdate`
      have hL : ∀ k ≤ 7,
          ((List.range k).foldl (fun acc L => swarNttLayerUpdate buf L acc)
            (swarNttBiasUpdate buf (c2StackSet (c2StackSet st1 ⟨1, by decide⟩ 0x18a#32)
              ⟨6, by decide⟩ (polyBufAddr buf)))) ⟨6, by decide⟩ = polyBufAddr buf := by
        intro k hk; induction k with
        | zero =>
          simp only [List.range_zero, List.foldl_nil, swarNttBiasUpdate,
            show ¬ (polyBufWordOff buf ≤ 6 ∧ 6 < polyBufWordOff buf + 64) by omega, ↓reduceIte,
            c2StackSet_same]
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hSnd : ∀ (stM : Fin 392 → BitVec 32),
              swarNttLayerUpdate buf m stM ⟨6, by decide⟩ = stM ⟨6, by decide⟩ := fun stM => by
            dsimp only [swarNttLayerUpdate]
            have hAux : ∀ r ≤ 2 ^ m,
                ((List.range r).foldl (fun acc blk =>
                  swarNttBlockUpdate (polyBufWordOff buf) (64 / 2 ^ m) blk
                    (BitVec.ofNat 32 ((core2ZetaU16 (2 ^ m + blk) * mlkemQInv32) % 2 ^ 32)) acc)
                  stM) ⟨6, by decide⟩ = stM ⟨6, by decide⟩ := by
              intro r hr; induction r with
              | zero => rfl
              | succ q ihq =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                simp only [swarNttBlockUpdate,
                  show ¬ (polyBufWordOff buf + q * (2 * (64 / 2 ^ m)) ≤ 6 ∧
                    6 < polyBufWordOff buf + q * (2 * (64 / 2 ^ m)) + 64 / 2 ^ m) by omega,
                  show ¬ (polyBufWordOff buf + q * (2 * (64 / 2 ^ m)) + 64 / 2 ^ m ≤ 6 ∧
                    6 < polyBufWordOff buf + q * (2 * (64 / 2 ^ m)) + 2 * (64 / 2 ^ m)) by omega,
                  ↓reduceIte]
                exact ihq (by omega)
            exact hAux (2 ^ m) (Nat.le_refl _)
          exact (hSnd _).trans (ihm (by omega))
      exact hL 7 (Nat.le_refl _)
    exact h6
  have hst2_7 : st2 ⟨7, by decide⟩ = arg := by
    dsimp only [st2]
    rw [hst2Out ⟨7, by decide⟩ (by decide) (by decide) (by dsimp only; omega)]
    dsimp only [st1]; rw [c2StackSet_ne _ (by decide), hst7]
  have s5 := c2_step_lw_stack (regs := r5) (st := st2) (csrs := csrs) (idx := ⟨7, by decide⟩)
    (by decide) (c2_fd 0x18a 2 ⟨.LW .x12 { base := .x2, offset := .int64 28 }⟩ (by decide))
    (by rw [h5_2]; decide)
  rw [hst2_7] at s5
  let r6 := r5.set .x12 arg
  have h2Imm : (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have s6 := c2_step_imm (d := ⟨r6, mkCore2Mem st2, csrs⟩) (rd := .x13) (v := arg &&& 2#32)
    (by decide) (c2_fd 0x18c 4 ⟨.ANDI .x13 .x12 (.int64 2)⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 2, rfl, by
      rw [RegFile.get_set_same _ (by decide), h2Imm]⟩)))))
  let r7 := r6.set .x13 (arg &&& 2#32)
  have s7 := c2_step_jal (d := ⟨r7, mkCore2Mem st2, csrs⟩) (tgt := 0x588) (by decide) (by decide)
    (by decide) (c2_fd 0x190 4 ⟨.JAL .x0 (.int64 1016)⟩ (by decide)) (by decide)
  rw [RegFile.set_x0] at s7
  have h13Eq : (r7.get .x13 == 0#32) = !canon := by
    dsimp only [r7, canon]
    rw [RegFile.get_set_same _ (by decide)]
    cases h : (arg &&& 2#32 == 0#32) <;> simp [bne, h]
  obtain ⟨r8, hCanR, h8_2, h8_3⟩ := c2_post_canon_chk_spec (regs := r7) (st := st2) (csrs := csrs)
    (buf := buf) (canon := canon)
    (by dsimp only [r7, r6]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h5_2])
    (by dsimp only [r7, r6]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h5_3])
    h13Eq hst2_4 hst2_6
  have hPoly1Eq : c2Poly st1 buf = c2Poly st buf := by
    unfold c2Poly c2PolyWords c2StackSlice
    apply congrArg polyOfWords128
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn])
    intro k hk _
    have hk128 : k < 128 := by rw [List.length_ofFn] at hk; exact hk
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hst1_buf _ (by dsimp only; omega)
  have hCanSnd := swarCanonBufStack_sound buf canon st2
  have hModFin : PolyModEq (c2Poly (swarCmdNttStack buf canon st) buf) (ntt (c2Poly st buf)) := by
    rw [← hPoly1Eq]; exact polyModEq_trans hCanSnd.2.1 hNttMod
  refine ⟨r8, ?_, h8_2, h8_3, fun i h1 h6 hOut => ?_, hModFin, fun hCan => ?_⟩
  · have hAll := (((((((s0.trans s1).trans s2).trans s3).trans s4).trans hNttR).trans s5).trans
      s6).trans (s7.trans hCanR)
    have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
    exact hCast hAll (by
      have h6a : 0x09e0#32 + BitVec.ofNat 32 (4 * (⟨6, by decide⟩ : Fin 392).val) = 0x09f8#32 := by
        decide
      have h7a : 0x09e0#32 + BitVec.ofNat 32 (4 * (⟨7, by decide⟩ : Fin 392).val) = 0x09fc#32 := by
        decide
      simp only [c2CmdNttLeak, List.append_assoc, List.cons_append, List.nil_append, h6a, h7a]
      rfl)
  · rw [show swarCmdNttStack buf canon st i = st2 i from hCanSnd.1 i hOut]
    dsimp only [st2]
    rw [hst2Out i h1 h6 hOut]
    exact c2StackSet_ne st (fun h => h6 (congrArg Fin.val h)) _
  · apply poly_eq_of_polyModEq_canon (polyOfWords128_length _)
      (by rw [← nttPrefix_seven]; exact nttPrefix_length 7 _ (polyOfWords128_length _))
      (fun k hk => by
        rw [polyOfWords128_getD _ hk, c2PolyWords_getD _ buf (by dsimp only [mlkemN] at hk; omega)]
        have hb := hCanSnd.2.2 hCan (k / 2) (by dsimp only [mlkemN] at hk; omega)
        by_cases he : k % 2 = 0 <;> simp only [he, ↓reduceIte]
        · exact hb.1
        · exact hb.2)
      (fun k hk => by
        have hNttLt : ∀ (f : Poly) (step off : Nat) (k : Nat), k < mlkemN →
            (nttLayer f step off).getD k 0 < mlkemQ := fun f step off k hk => by
          unfold nttLayer
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
          dsimp only [Option.map_some, Option.getD_some]
          split <;> exact Nat.mod_lt _ (by decide)
        rw [← nttPrefix_seven]; exact hNttLt (nttPrefix 6 (c2Poly st buf)) 64 2 k hk)
      hModFin

/-! ## 3. `.Lcmd_poly_op` (`0x708 → 0x070`/`0x06c`: `POLY0 ± POLY1` & `.Lpop_flag`) -/

/-- Exact secret-independent leakage trace of `.Lpop_loop` iteration (`k < 128`). -/
noncomputable def c2PolyOpIterLeak (isSub : Bool) (k : Nat) : LeakTrace 32 :=
  let a0 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))
  let a1 := 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + k))
  [ .fetch 0x720#32 4, .load a0 .W32, .fetch 0x724#32 2, .load a1 .W32
  , .fetch 0x726#32 2, .branch isSub ] ++
  (if isSub then [ .fetch 0x72c#32 4, .fetch 0x730#32 4 ]
   else [ .fetch 0x728#32 2, .fetch 0x72a#32 2, .jump ]) ++
  [ .fetch 0x734#32 4, .store a0 .W32, .fetch 0x738#32 2, .fetch 0x73a#32 2
  , .fetch 0x73c#32 4, .branch (decide (k + 1 ≠ 128)) ]

/-- Exact secret-independent leakage trace of `.Lcmd_poly_op` add/sub (`0x708 → 0x070`). -/
noncomputable def c2CmdPolyOpLeak (isSub : Bool) : LeakTrace 32 :=
  [ .fetch 0x708#32 4, .fetch 0x70c#32 4, .branch false, .fetch 0x710#32 2, .fetch 0x712#32 2
  , .fetch 0x714#32 4, .fetch 0x718#32 4, .fetch 0x71c#32 4 ] ++
  ((List.range 128).map (c2PolyOpIterLeak isSub)).flatten ++
  [ .fetch 0x740#32 4, .fetch 0x744#32 2, .load 0x09f0#32 .W32
  , .fetch 0x746#32 2, .load 0x075c#32 .W32, .fetch 0x748#32 4, .jump ] ++
  c2ScalePolyLeak false 0x74c#32 ++
  [ .fetch 0x74c#32 4, .jump ]

theorem c2CmdPolyOpLeak_safe (isSub : Bool) : C2LeakSafe (c2CmdPolyOpLeak isSub) := by
  have hIter : ∀ k < 128, C2LeakSafe (c2PolyOpIterLeak isSub k) := fun k hk => by
    have ha0 : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))).toNat ∧
        (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))).toNat < 0x1000 := by
      constructor <;> wnf_omega
    refine c2LeakSafe_append (c2LeakSafe_append ?_ ?_) ?_
    · exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
        (c2LeakSafe_cons trivial
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons trivial c2LeakSafe_nil)))))
    · cases isSub <;> exact c2LeakSafe_check_events _ (by decide +kernel)
    · exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
        (c2LeakSafe_cons ha0
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons trivial c2LeakSafe_nil)))))
  refine c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append
    (c2LeakSafe_check_events _ (by decide +kernel)) (c2LeakSafe_flatten fun l hl => ?_))
    (c2LeakSafe_check_events _ (by decide +kernel))) (c2ScalePolyLeak_safe false 0x74c#32))
    (c2LeakSafe_check_events _ (by decide +kernel))
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  exact hIter k (List.mem_range.mp hk)

/-- Functional stack update of `.Lcmd_poly_op` (`isSub = false`: `POLY0 + POLY1`, `true`:
`POLY1 - POLY0`, canonicalized `< 3329` via `scale_1`). -/
noncomputable def swarPolyOpStack (isSub : Bool) (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  let qPair := BitVec.ofNat 32 (packSwar16 mlkemQ mlkemQ)
  let stRaw : Fin 392 → BitVec 32 := fun i =>
    if h : 136 ≤ i.val ∧ i.val < 264 then
      let w0 := st i
      let w1 := st ⟨i.val - 128, by omega⟩
      if isSub then w1 + qPair - w0 else w0 + w1
    else st i
  swarCanonBufStack false true stRaw

/-- **`.Lcmd_poly_op` Add/Sub (`0x708 → 0x070`) `C2Reach` + Exact Spec:**
Given canonical `< 3329` polynomials in `POLY0` and `POLY1`, computes exact `polyAdd`
(`arg = 0`) or `polySub (c2Poly st true) (c2Poly st false)` (`arg = 1`) mod `3329` in `POLY0`
(canonical `< 3329`), preserving `POLY1` and all header slots. -/
theorem c2_cmd_poly_op_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {isSub : Bool}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx12 : regs.get .x12 = if isSub then 1#32 else 0#32)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (hBnd0 : ∀ (i : Nat) (hi : i < 128),
      swarLo16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
      swarHi16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ)
    (hBnd1 : ∀ (i : Nat) (hi : i < 128),
      swarLo16 (st ⟨8 + i, by omega⟩).toNat < mlkemQ ∧
      swarHi16 (st ⟨8 + i, by omega⟩).toNat < mlkemQ) :
    let st' := swarPolyOpStack isSub st
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x708⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x070⟩ (c2CmdPolyOpLeak isSub) ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      (∀ i : Fin 392, ¬ (136 ≤ i.val ∧ i.val < 264) → st' i = st i) ∧
      (∀ (i : Nat) (hi : i < 128),
        swarLo16 (st' ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (st' ⟨136 + i, by omega⟩).toNat < mlkemQ) ∧
      c2Poly st' false =
        (if isSub then polySub (c2Poly st true) (c2Poly st false)
         else polyAdd (c2Poly st false) (c2Poly st true)) := by
  let qPair := BitVec.ofNat 32 (packSwar16 mlkemQ mlkemQ)
  have p0 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x13) (v := 2#32) (by decide)
    (c2_fd 0x708 4 ⟨.ADDI .x13 .x0 (.int64 2)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 2, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r1 := regs.set .x13 2#32
  have hbge : (!(r1.get .x12).slt (r1.get .x13)) = false := by
    dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
                                                       hx12]
    cases isSub <;> decide
  have p1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, csrs⟩) (tgt := 0x750) (taken := false)
    (by decide) (by decide) (by decide)
    (c2_fd 0x70c 4 ⟨.BGE .x12 .x13 (.int64 68)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr ⟨.x12, .x13, rfl, hbge⟩))) (by decide)
  have p2 := c2_step_imm (d := ⟨r1, mkCore2Mem st, csrs⟩) (rd := .x10)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 136)) (by decide)
    (c2_fd 0x710 2 ⟨.ADDI .x10 .x2 (.int64 544)⟩ (by decide +kernel))
    (Or.inl ⟨.x2, 544, rfl, by rw [RegFile.get_set_of_ne _ (by decide), hx2]; decide⟩)
  let r2 := r1.set .x10 (0x09e0#32 + BitVec.ofNat 32 (4 * 136))
  have p3 := c2_step_imm (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x11)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 8)) (by decide)
    (c2_fd 0x712 2 ⟨.ADDI .x11 .x2 (.int64 32)⟩ (by decide +kernel))
    (Or.inl ⟨.x2, 32, rfl, by
      dsimp only [r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
      rw [hx2]; decide⟩)
  let r3 := r2.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * 8))
  have p4 := c2_step_imm (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x15)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 264)) (by decide)
    (c2_fd 0x714 4 ⟨.ADDI .x15 .x10 (.int64 512)⟩ (by decide +kernel))
    (Or.inl ⟨.x10, 512, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide⟩)
  let r4 := r3.set .x15 (0x09e0#32 + BitVec.ofNat 32 (4 * 264))
  have hr4_3 : r4.get .x3 = 3329#32 := by
    dsimp only [r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
    exact hx3
  have p5 := c2_step_imm (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x6) (v := 3329#32 <<< 16)
    (by decide +kernel) (c2_fd 0x718 4 ⟨.SLLI .x6 .x3 16⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x3, 16, rfl, by decide, by rw [hr4_3]⟩))))))
  let r5 := r4.set .x6 (3329#32 <<< 16)
  have hqPairEq : (3329#32 <<< 16) ||| 3329#32 = qPair := by decide
  have p6 := c2_step_alu3 (d := ⟨r5, mkCore2Mem st, csrs⟩) (rd := .x6) (v := qPair) (by decide)
    (c2_fd 0x71c 4 ⟨.OR .x6 .x6 .x3⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x6, .x3, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hr4_3,
        hqPairEq]⟩)))))
  let r6 := r5.set .x6 qPair
  let stRaw : Fin 392 → BitVec 32 := fun i =>
    if h : 136 ≤ i.val ∧ i.val < 264 then
      let w0 := st i; let w1 := st ⟨i.val - 128, by omega⟩
      if isSub then w1 + qPair - w0 else w0 + w1
    else st i
  let Inv : Nat → MachineState 32 → Prop := fun k s =>
    ∃ rf stK,
      s = ⟨⟨rf, mkCore2Mem stK, csrs⟩, Int64.ofNat (if k = 128 then 0x740 else 0x720)⟩ ∧
      rf.get .x2 = 0x09e0#32 ∧ rf.get .x3 = 3329#32 ∧ rf.get .x6 = qPair ∧
      rf.get .x12 = (if isSub then 1#32 else 0#32) ∧
      rf.get .x15 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264) ∧
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k)) ∧
      rf.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + k)) ∧
      (∀ i : Fin 392, stK i = if 136 ≤ i.val ∧ i.val < 136 + k then stRaw i else st i)
  have hInit : Inv 0 ⟨⟨r6, mkCore2Mem st, csrs⟩, Int64.ofNat 0x720⟩ :=
    ⟨r6, st, rfl,
      by dsimp only [r6, r5, r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hx2,
      by dsimp only [r6, r5]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hr4_3,
      RegFile.get_set_same _ (by decide) _,
      by dsimp only [r6, r5, r4, r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hx12,
      by dsimp only [r6, r5]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact RegFile.get_set_same _ (by decide) _,
      by dsimp only [r6, r5, r4, r3]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact RegFile.get_set_same _ (by decide) _,
      by dsimp only [r6, r5, r4]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact RegFile.get_set_same _ (by decide) _,
      fun i => by rw [ite_eq_right (by omega)]⟩
  obtain ⟨sF, hInvF, hLoop⟩ := c2Reach_loop (n := 128) (Inv := Inv) (Δf := c2PolyOpIterLeak isSub)
    hInit fun k hk s hs => by
      rcases hs with ⟨rf, stK, rfl, h2, h3, h6, h12, h15, h10, h11, hStK⟩
      simp only [show k ≠ 128 by omega, ↓reduceIte]
      let i0 : Fin 392 := ⟨136 + k, by omega⟩
      let i1 : Fin 392 := ⟨8 + k, by omega⟩
      have hst0 : stK i0 = st i0 := by rw [hStK i0, ite_eq_right (by dsimp only [i0]; omega)]
      have hst1 : stK i1 = st i1 := by rw [hStK i1, ite_eq_right (by dsimp only [i1]; omega)]
      let w0 := st i0; let w1 := st i1
      have a0 := c2_step_lw_stack (regs := rf) (st := stK) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x720 4 ⟨.LW .x13 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
        (by rw [h10]; simp [i0])
      rw [hst0] at a0; let f1 := rf.set .x13 w0
      have a1 := c2_step_lw_stack (regs := f1) (st := stK) (csrs := csrs) (idx := i1) (by decide)
        (c2_fd 0x724 2 ⟨.LW .x14 { base := .x11, offset := .int64 0 }⟩ (by decide +kernel))
        (by rw [RegFile.get_set_of_ne _ (by decide), h11]; simp [i1])
      rw [hst1] at a1; let f2 := f1.set .x14 w1
      have hbne12 : (f2.get .x12 != f2.get .x0) = isSub := by
        dsimp only [f2, f1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_x0, h12]
        cases isSub <;> decide
      have a2 := c2_step_branch (d := ⟨f2, mkCore2Mem stK, csrs⟩) (tgt := 0x72c) (taken := isSub)
        (by decide) (by decide) (by decide)
        (c2_fd 0x726 2 ⟨.BNE .x12 .x0 (.int64 6)⟩ (by decide +kernel))
        (Or.inr (Or.inl ⟨.x12, .x0, rfl, hbne12⟩)) (by decide)
      let res := if isSub then w1 + qPair - w0 else w0 + w1
      have hMid : ∃ f3,
          C2Reach ⟨⟨f2, mkCore2Mem stK, csrs⟩, Int64.ofNat (if isSub = true then 0x72c else 0x728)⟩
            ⟨⟨f3, mkCore2Mem stK, csrs⟩, Int64.ofNat 0x734⟩
            (if isSub then [.fetch 0x72c#32 4, .fetch 0x730#32 4]
             else [.fetch 0x728#32 2, .fetch 0x72a#32 2, .jump]) ∧
          f3.get .x13 = res ∧
          (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → f3.get r = rf.get r) := by
        cases isSub
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have c0 := c2_step_alu3 (d := ⟨f2, mkCore2Mem stK, csrs⟩) (rd := .x13) (v := w0 + w1)
            (by decide +kernel) (c2_fd 0x728 2 ⟨.ADD .x13 .x13 .x14⟩ (by decide +kernel))
            (Or.inl ⟨.x13, .x14, rfl, by
              dsimp only [f2, f1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
                RegFile.get_set_same _ (by decide)]⟩)
          let f3 := f2.set .x13 (w0 + w1)
          have c1 := c2_step_jal (d := ⟨f3, mkCore2Mem stK, csrs⟩) (tgt := 0x734) (by decide)
            (by decide +kernel) (by decide +kernel) (c2_fd 0x72a 2 ⟨.JAL .x0 (.int64 10)⟩
                  (by decide +kernel)) (by decide +kernel)
          rw [RegFile.set_x0] at c1
          refine ⟨f3, c0.trans c1, RegFile.get_set_same _ (by decide) _, fun r h13 h14 => by
            dsimp only [f3, f2, f1]
            rw [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h14.symm,
              RegFile.get_set_of_ne _ h13.symm]⟩
        · simp only [↓reduceIte]
          have c0 := c2_step_alu3 (d := ⟨f2, mkCore2Mem stK, csrs⟩) (rd := .x14) (v := w1 + qPair)
            (by decide +kernel) (c2_fd 0x72c 4 ⟨.ADD .x14 .x14 .x6⟩ (by decide +kernel))
            (Or.inl ⟨.x14, .x6, rfl, by
              dsimp only [f2, f1]
              rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), h6]⟩)
          let f2' := f2.set .x14 (w1 + qPair)
          have c1 := c2_step_alu3 (d := ⟨f2', mkCore2Mem stK, csrs⟩) (rd := .x13)
            (v := w1 + qPair - w0) (by decide +kernel) (c2_fd 0x730 4 ⟨.SUB .x13 .x14 .x13⟩
                                         (by decide +kernel))
            (Or.inr (Or.inl ⟨.x14, .x13, rfl, by
              dsimp only [f2', f2, f1]
              rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))
          let f3 := f2'.set .x13 (w1 + qPair - w0)
          refine ⟨f3, c0.trans c1, RegFile.get_set_same _ (by decide) _, fun r h13 h14 => by
            dsimp only [f3, f2', f2, f1]
            rw [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h14.symm,
              RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h13.symm]⟩
      obtain ⟨f3, hMidR, hf3_13, hf3P⟩ := hMid
      have a3 := c2_step_sw_stack (regs := f3) (st := stK) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x734 4 ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
        (by rw [hf3P .x10 (by decide) (by decide), h10]; simp [i0])
      rw [hf3_13] at a3
      let stK' := c2StackSet stK i0 res
      let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (k + 1)))
      let n11 := 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (k + 1)))
      have hAdd10 : (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + k))) + 4#32 = n10 := by
        dsimp only [n10]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hAdd11 : (0x09e0#32 + BitVec.ofNat 32 (4 * (8 + k))) + 4#32 = n11 := by
        dsimp only [n11]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have a4 := c2_step_imm (d := ⟨f3, mkCore2Mem stK', csrs⟩) (rd := .x10) (v := n10) (by decide)
        (c2_fd 0x738 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide +kernel))
        (Or.inl ⟨.x10, 4, rfl, by rw [hf3P .x10 (by decide) (by decide), h10]; exact hAdd10.symm⟩)
      let f4 := f3.set .x10 n10
      have a5 := c2_step_imm (d := ⟨f4, mkCore2Mem stK', csrs⟩) (rd := .x11) (v := n11) (by decide)
        (c2_fd 0x73a 2 ⟨.ADDI .x11 .x11 (.int64 4)⟩ (by decide +kernel))
        (Or.inl ⟨.x11, 4, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), hf3P .x11 (by decide) (by decide), h11]
          exact hAdd11.symm⟩)
      let f5 := f4.set .x11 n11
      have hf5_15 : f5.get .x15 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264) := by
        dsimp only [f5, f4]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), hf3P .x15 (by decide) (by decide), h15]
      have hbne : (f5.get .x10 != f5.get .x15) = decide (k + 1 ≠ 128) := by
        dsimp only [f5]; rw [RegFile.get_set_of_ne _ (by decide),
                                                           RegFile.get_set_same _ (by decide),
          hf5_15]; dsimp only [n10]
        by_cases he : k + 1 = 128
        · rw [he]; simp
        · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (k + 1))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * 264) := by
            intro h; have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have a6 := c2_step_branch (d := ⟨f5, mkCore2Mem stK', csrs⟩) (tgt := 0x720)
        (taken := decide (k + 1 ≠ 128)) (by decide) (by decide) (by decide)
        (c2_fd 0x73c 4 ⟨.BNE .x10 .x15 (.int64 (-28))⟩ (by decide +kernel))
        (Or.inr (Or.inl ⟨.x10, .x15, rfl, hbne⟩)) (by decide)
      have hPcIf : (if decide (k + 1 ≠ 128) = true then 0x720 else 0x73c + 4) =
          if k + 1 = 128 then 0x740 else 0x720 := by by_cases h : k + 1 = 128 <;> simp [h]
      rw [hPcIf] at a6
      refine ⟨_, ⟨f5, stK', rfl,
        by dsimp only [f5, f4]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
           exact (hf3P .x2 (by decide) (by decide)).trans h2,
        by dsimp only [f5, f4]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
           exact (hf3P .x3 (by decide) (by decide)).trans h3,
        by dsimp only [f5, f4]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
           exact (hf3P .x6 (by decide) (by decide)).trans h6,
        by dsimp only [f5, f4]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
           exact (hf3P .x12 (by decide) (by decide)).trans h12,
        hf5_15,
        by dsimp only [f5]; rw [RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_same _ (by decide)],
        RegFile.get_set_same _ (by decide) _, fun i => ?_⟩, ?_⟩
      · dsimp only [stK']
        by_cases hi : i = i0
        · subst hi; rw [c2StackSet_same, ite_eq_left (by dsimp only [i0]; omega)]
          dsimp only [stRaw]; rw [dite_eq_left (by dsimp only [i0]; omega)]
          have hsub : (⟨i0.val - 128, by dsimp only [i0]; omega⟩ : Fin 392) = i1 :=
            Fin.ext (by dsimp only [i0, i1]; omega)
          rw [hsub]
        · rw [c2StackSet_ne _ hi, hStK i]
          have hne0 : i.val ≠ 136 + k := fun h => hi (Fin.ext h)
          by_cases hc : 136 ≤ i.val ∧ i.val < 136 + k
          · rw [ite_eq_left hc, ite_eq_left (by omega)]
          · rw [ite_eq_right hc, ite_eq_right (by omega)]
      · have hAll := ((((((a0.trans a1).trans a2).trans hMidR).trans a3).trans a4).trans a5).trans
          a6
        have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 :=
          fun h e => e ▸ h
        exact hCast hAll (by
          simp only [c2PolyOpIterLeak, i0, i1, List.append_assoc, List.cons_append,
            List.nil_append])
  rcases hInvF with ⟨rfF, stF, rfl, hF2, hF3, _, _, _, _, _, hStF⟩
  simp only [↓reduceIte] at hLoop
  have hstFEq : stF = stRaw := by
    funext i; rw [hStF i]
    by_cases hc : 136 ≤ i.val ∧ i.val < 264
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]; dsimp only [stRaw]; rw [dite_eq_right hc]
  rw [hstFEq] at hLoop
  have hstRaw4 : stRaw ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [stRaw]; rw [dite_eq_right (by decide)]; exact hst4
  have q0 := c2_step_imm (d := ⟨rfF, mkCore2Mem stRaw, csrs⟩) (rd := .x10)
    (v := polyBufAddr false) (by decide)
    (c2_fd 0x740 4 ⟨.ADDI .x10 .x2 (.int64 544)⟩ (by decide +kernel))
    (Or.inl ⟨.x2, 544, rfl, by rw [hF2]; decide⟩)
  let rq1 := rfF.set .x10 (polyBufAddr false)
  have q1 := c2_step_lw_stack (regs := rq1) (st := stRaw) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide +kernel) (c2_fd 0x744 2 ⟨.LW .x11
      { base := .x2, offset := .int64 16 }⟩ (by decide +kernel))
    (by rw [RegFile.get_set_of_ne _ (by decide), hF2]; decide)
  rw [hstRaw4] at q1; let rq2 := rq1.set .x11 0x0758#32
  have hro1 : core2RodataWords.getD 1 0#32 = 0x0013afb8#32 := by decide
  have q2 := c2_step_lw_rodata (regs := rq2) (st := stRaw) (csrs := csrs) (idx := ⟨1, by decide⟩)
    (by decide +kernel) (c2_fd 0x746 2 ⟨.LW .x11
      { base := .x11, offset := .int64 4 }⟩ (by decide +kernel))
    (by rw [RegFile.get_set_same _ (by decide)]; decide)
  rw [hro1] at q2; let rq3 := rq2.set .x11 0x0013afb8#32
  have q3 := c2_step_jal (d := ⟨rq3, mkCore2Mem stRaw, csrs⟩) (tgt := 0x108) (by decide)
    (by decide +kernel) (by decide +kernel) (c2_fd 0x748 4 ⟨.JAL .x1 (.int64 (-1600))⟩
          (by decide +kernel)) (by decide +kernel)
  let rq4 := rq3.set .x1 0x74c#32
  obtain ⟨rq5, hScR, hScP⟩ := c2_scale_poly_spec (regs := rq4) (st := stRaw) (csrs := csrs)
    (buf := false) (zu := 0x0013afb8#32) (ra := 0x74c#32)
    (RegFile.get_set_same _ (by decide) _) (by decide)
    (by dsimp only [rq4, rq3, rq2, rq1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact hF3)
    (by dsimp only [rq4, rq3, rq2]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact RegFile.get_set_same _ (by decide) _)
    (by dsimp only [rq4]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
  have q4 := c2_step_jal (d := ⟨rq5, mkCore2Mem (swarPolyOpStack isSub st), csrs⟩)
    (tgt := 0x070) (by decide) (by decide) (by decide)
    (c2_fd 0x74c 4 ⟨.JAL .x0 (.int64 (-1756))⟩ (by decide +kernel)) (by decide +kernel)
  rw [RegFile.set_x0] at q4
  have hCanSnd := swarCanonBufStack_sound false true stRaw
  refine ⟨rq5, ?_,
    by rw [hScP .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
       dsimp only [rq4, rq3, rq2, rq1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
       exact hF2,
    by rw [hScP .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
       dsimp only [rq4, rq3, rq2, rq1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
       exact hF3,
    fun i hi => by
      rw [show swarPolyOpStack isSub st i =
        stRaw i from hCanSnd.1 i (by simpa [polyBufWordOff] using hi)]
      dsimp only [stRaw]; rw [dite_eq_right hi],
    fun i hi => hCanSnd.2.2 rfl i hi, ?_⟩
  · have hAll := (((((((((((p0.trans p1).trans p2).trans p3).trans p4).trans p5).trans p6).trans
      hLoop).trans q0).trans q1).trans q2).trans q3).trans (hScR.trans q4)
    have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
    exact hCast hAll (by
      simp only [c2CmdPolyOpLeak, List.append_assoc, List.cons_append, List.nil_append,
        show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨4,
          by decide⟩ : Fin 392).val)) = 0x09f0#32 by decide,
        show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨1,
          by decide⟩ : Fin 90).val)) = 0x075c#32 by decide])
  · -- Exact equality with `polyAdd` / `polySub`
    have hLenR : (if isSub then polySub (c2Poly st true) (c2Poly st false)
        else polyAdd (c2Poly st false) (c2Poly st true)).length = mlkemN := by
      cases isSub <;> simp [polyAdd, polySub]
    apply poly_eq_of_polyModEq_canon (polyOfWords128_length _) hLenR
    · intro k hk
      rw [polyOfWords128_getD _ hk, c2PolyWords_getD _ false (by dsimp only [mlkemN] at hk; omega)]
      have hb := hCanSnd.2.2 rfl (k / 2) (by dsimp only [mlkemN] at hk; omega)
      by_cases he : k % 2 = 0 <;> simp only [he, ↓reduceIte]
      · exact hb.1
      · exact hb.2
    · intro k hk
      cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · unfold polyAdd
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        exact Nat.mod_lt _ (by decide)
      · unfold polySub
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        exact Nat.mod_lt _ (by decide)
    · intro idx hidx
      have hw : idx / 2 < 128 := by dsimp only [mlkemN] at hidx; omega
      have hModSt : (c2Poly (swarPolyOpStack isSub st) false).getD idx 0 % mlkemQ =
          (c2Poly stRaw false).getD idx 0 % mlkemQ := hCanSnd.2.1 idx hidx
      dsimp only [c2Poly] at hModSt
      rw [hModSt]
      have hqLo : swarLo16 qPair.toNat = mlkemQ := by decide
      have hqHi : swarHi16 qPair.toNat = mlkemQ := by decide
      have hq : mlkemQ = 3329 := rfl
      have hb0 := hBnd0 (idx / 2) hw
      have hb1 := hBnd1 (idx / 2) hw
      have hFin0 : (⟨polyBufWordOff false + idx / 2, by simp [polyBufWordOff]; omega⟩ : Fin 392) =
          ⟨136 + idx / 2, by omega⟩ := Fin.ext rfl
      have hFin1 : (⟨polyBufWordOff true + idx / 2, by simp [polyBufWordOff]; omega⟩ : Fin 392) =
          ⟨8 + idx / 2, by omega⟩ := Fin.ext rfl
      have hSubIdx : (⟨136 + idx / 2 - 128, by omega⟩ : Fin 392) = ⟨8 + idx / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      cases isSub
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold polyAdd
        conv => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
        dsimp only [Option.map_some, Option.getD_some, c2Poly]
        rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx,
          c2PolyWords_getD _ false hw, c2PolyWords_getD _ false hw, c2PolyWords_getD _ true hw,
          hFin0, hFin1]
        dsimp only [stRaw]
        rw [dite_eq_left (by omega), hSubIdx]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hadd := swar_bv32_add_lanes (st ⟨136 + idx / 2, by omega⟩) (st ⟨8 + idx / 2, by omega⟩)
          (by omega) (by omega)
        by_cases he : idx % 2 = 0
        · simp only [he, ↓reduceIte, hadd.1, Nat.mod_mod]
        · simp only [he, ↓reduceIte, hadd.2, Nat.mod_mod]
      · simp only [↓reduceIte]
        unfold polySub
        conv => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
        dsimp only [Option.map_some, Option.getD_some, c2Poly]
        rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx,
          c2PolyWords_getD _ false hw, c2PolyWords_getD _ true hw, c2PolyWords_getD _ false hw,
          hFin0, hFin1]
        dsimp only [stRaw]
        rw [dite_eq_left (by omega), hSubIdx]
        simp only [↓reduceIte]
        have hadd := swar_bv32_add_lanes (st ⟨8 + idx / 2, by omega⟩) qPair
          (by rw [hqLo]; omega) (by rw [hqHi]; omega)
        have hsub := swar_bv32_sub_lanes (st ⟨8 + idx / 2, by omega⟩ + qPair)
          (st ⟨136 + idx / 2, by omega⟩)
          (by rw [hadd.1, hqLo]; omega) (by rw [hadd.2, hqHi]; omega)
        by_cases he : idx % 2 = 0
        · simp only [he, ↓reduceIte, hsub.1, hadd.1, hqLo, Nat.mod_mod]
          rw [Nat.mod_eq_of_lt hb0.1]
        · simp only [he, ↓reduceIte, hsub.2, hadd.2, hqHi, Nat.mod_mod]
          rw [Nat.mod_eq_of_lt hb0.2]

/-- Exact secret-independent PC trace of `.Lcmd_poly_op` flag read (`0x708 → 0x750 → 0x06c`). -/
def c2CmdPopFlagPcs : List (BitVec 32) :=
  [0x708#32, 0x70c#32, 0x750#32, 0x752#32, 0x754#32]

/-- **`.Lcmd_poly_op` (`arg ≥ 2`, `.Lpop_flag`, `0x708 → 0x06c`) `CoreIoExec 2` Spec:**
Pushes `st[3]` (`ek_bad` flag at `12(sp)`) to `FIFO2` and jumps to `.Lcmd_done_wait` (`0x06c`). -/
theorem core2_cmd_pop_flag_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} {es : List (BitVec 32)}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x708#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg) (hge2 : (!arg.slt 2#32) = true)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hent : (sh₀.fifos.get ⟨2, by decide⟩).entries = es) (hlen : es.length < bioFifoDepth) :
    let flag := st ⟨3, by decide⟩
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = c2CmdPopFlagPcs.length →
        CoreIoExec 2 c₀ sh₀ clks c₁ sh₁ [.fifoPush ⟨2, by decide⟩ flag] c2CmdPopFlagPcs) ∧
      Core2SafeOps [.fifoPush ⟨2, by decide⟩ flag] ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x06c#32 ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = es ++ [flag] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  have hx2' : c₀.toScratchRegFile.get .x2 = 0x09e0#32 := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx2
  have hx12' : c₀.toScratchRegFile.get .x12 = arg := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx12
  have a0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x13) (v := 2#32)
    (by decide +kernel) (c2_fd 0x708 4 ⟨.ADDI .x13 .x0 (.int64 2)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 2, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r1 := c₀.toScratchRegFile.set .x13 2#32
  have a1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x750) (taken := true)
    (by decide) (by decide) (by decide)
    (c2_fd 0x70c 4 ⟨.BGE .x12 .x13 (.int64 68)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr ⟨.x12, .x13, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hx12', hge2]⟩)))
    (by decide)
  have a2 := c2_step_lw_stack (regs := r1) (st := st) (csrs := {}) (idx := ⟨3, by decide⟩)
    (by decide +kernel) (c2_fd 0x750 2 ⟨.LW .x10
      { base := .x2, offset := .int64 12 }⟩ (by decide +kernel))
    (by rw [RegFile.get_set_of_ne _ (by decide), hx2']; decide)
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst
      ((a0.trans a1).trans a2) (c2LeakSafe_check_events _ (by decide +kernel))
  have hcA10 : cA.regs.get .x10 = st ⟨3, by decide⟩ := by
    rw [hregA .x10 (by decide), RegFile.get_set_same _ (by decide)]
  have hPush := fun clk => core2_io_fifoPush2 (c := cA) (sh := shA) (pc := 0x752) (sz := 2)
    (rs := .x10) (es := es) (ins := ⟨.ADD .x18 .x0 .x10⟩) clk hntA hnpA hpcA himA
      (by decide +kernel)
    (Or.inr rfl) (by decide) (hfifA ▸ hent) hlen
  let cB : BioCoreState :=
    { cA with pc := ((BitVec.ofNat 32 0x752 &&& ~~~1#32) + 2#32) &&& ~~~1#32 }
  let shB : BioSharedState :=
    { shA with fifos := shA.fifos.set ⟨2, by decide⟩ ((shA.fifos.get ⟨2,
                                               by decide⟩).push (cA.regs.get .x10)) }
  have a3 := c2_step_jal (d := ⟨cB.toScratchRegFile, mkCore2Mem st, {}⟩) (tgt := 0x06c)
    (by decide +kernel) (by decide +kernel) (by
                                               decide +kernel) (c2_fd 0x754 4 ⟨.JAL .x0 (.int64
                                                 (-1768))⟩ (by decide +kernel))
    (by decide)
  rw [RegFile.set_x0] at a3
  obtain ⟨cC, shC, hExC, hntC, hnpC, hpcC, hregC, _, _, himC, hstC, hfifC, hevC, hfevC⟩ :=
    c2Reach_to_coreIoExec (core₀ := cB) (sh₀ := shB) (by decide) (by decide) (by decide)
      hntA hnpA (by dsimp only [cB]; decide) himA hstA a3 (c2LeakSafe_check_events _
                      (by decide +kernel))
  refine ⟨cC, shC, fun clks hcl => ?_, hcA10 ▸ (hPush 0#30).2.1, hntC, hnpC, hpcC, ?_, ?_,
    himC, hstC, ?_, ?_, ?_, ?_⟩
  · rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | _⟩⟩⟩⟩⟩ <;>
      simp [c2CmdPopFlagPcs] at hcl
    have hA := hExA [k0, k1, k2] (by simp [fetchPcsOfLeak])
    have hB := (hPush k3).1
    have hC := hExC [k4] (by simp [fetchPcsOfLeak])
    have hAll := (hA.trans hB).trans hC
    rw [hcA10] at hAll
    simpa [c2CmdPopFlagPcs, fetchPcsOfLeak, hpcA] using hAll
  · rw [hregC .x2 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
    dsimp only [cB]; rw [hregA .x2 (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx2']
  · rw [hregC .x3 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
    dsimp only [cB]; rw [hregA .x3 (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
                                    hx3]
  · rw [hfifC]; exact (hPush 0#30).2.2.1.trans (by rw [hcA10])
  · intro f' hf'; rw [hfifC, (hPush 0#30).2.2.2.1 f' hf', hfifA]
  · rw [hevC, hevA]
  · rw [hfevC, hfevA]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
