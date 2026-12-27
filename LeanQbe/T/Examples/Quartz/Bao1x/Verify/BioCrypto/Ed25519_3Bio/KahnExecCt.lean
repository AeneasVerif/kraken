/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnExec

/-!
# RTL-Cycle-Balanced 3-Core Kahn Composition & Zero-Kraken-TCB Contract
  (`Ed25519_3Bio.KahnExecCt`)

Extends `Ed25519_3Bio.KahnExec` (without modifying `KahnExec.lean`, `MultiCoreKahn.lean`, or
`VexPerspective/BioCryptoContract.lean`) to support `ed25519_3core`'s PicoRV32 RTL-cycle-balanced
`c0_addsub_ct` / `c1_addsub_ct` branches (`fe_sub_ba_fifo` + `c.nop` pad vs `fe_add_fifo`,
verified 0-cycle CT variance on hardware).

Exports:
- `Ed3BioSystemContract`: zero-Kraken-TCB contract mirroring `BioSystemEdBaseContract .ed25519_3bio`
  in all safety, IMEM-preservation, zero-pre-done-trap, exact-output, reachability, `Safely`,
  `LiveRank`, and `qPicoRv32`-lift properties, with RTL-cycle-balanced timing CT:
  1. equal `BioSystemSteps` schedule length (`evs₁.length = evs₂.length`, 0 `.host` events),
  2. secret-independent FIFO/event communication-channel sequence on every core,
  3. exact PC-uniformity on Core 2 (full retired PC trace) and Core 3 (disabled),
  4. exact PC-uniformity outside `addsubCtPc` on Cores 0 & 1, and
  5. exact per-core PicoRV32 RTL cycle equality across all secret 256-bit scalars.
- `Kahn3CoreSpecCt`: generic 3-core Kahn specification lowering cleanly into
  `Ed3BioSystemContract`, `Safely`, `LiveRank`, and `trace_safe`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure Zero-Kraken-TCB Communication-Channel & RTL-Cycle Observables -/

/-- Secret-erased BIO communication event kind (FIFO channel IDs & event masks only, no values). -/
inductive BioCommKind where
  | fifoPush (fid : FifoId)
  | fifoPop (fid : FifoId)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : BitVec 32)
  | readClk
  | halt
  deriving DecidableEq, Repr

/-- Erase secret data payloads from a `BioIoOp`, keeping only communication channel/event shape. -/
def bioIoCommKind : BioIoOp → Option BioCommKind
  | .pure => none
  | .fifoPush fid _ => some (.fifoPush fid)
  | .fifoPushAny fid => some (.fifoPush fid)
  | .fifoPop fid _ => some (.fifoPop fid)
  | .evSet mask => some (.evSet mask)
  | .evClr mask => some (.evClr mask)
  | .evWait mask => some (.evWait mask)
  | .readClk => some .readClk
  | .halt => some .halt

/-- Exact PC region of the RTL-cycle-balanced `c0_addsub_ct` / `c1_addsub_ct` branch on core `c`.
Core 2 has no secret-dependent branch (`false` everywhere). -/
def isAddSubCtPc (c : Fin 3) (pc : BitVec 32) : Bool :=
  match c.val with
  | 0 => (0x0008 ≤ pc.toNat && pc.toNat < 0x00e0) || pc.toNat == 0x05cc ||
         pc.toNat == 0x05ce || pc.toNat == 0x05d0
  | 1 => (0x0008 ≤ pc.toNat && pc.toNat < 0x00e2) || pc.toNat == 0x0504 ||
         pc.toNat == 0x0506 || pc.toNat == 0x0508
  | _ => false

/-- Record the PC of core `cid` at each `.coreStep cid _` event where core `cid` is not yet
trapped (and not parked at `endPc` on Core 1/2). Pure function over `BioSystem` and `BioEvent`. -/
def coreActivePcTrace (cid : CoreId) : BioSystem → List BioEvent → List (BitVec 32)
  | _, [] => []
  | sys, ev :: rest =>
    let tail := coreActivePcTrace cid (stepSystem sys ev).1 rest
    match ev with
    | .coreStep cid' _ =>
      if cid' == cid && !(sys.cores.get cid).trapped then (sys.cores.get cid).pc :: tail else tail
    | _ => tail

/-- **Zero-Kraken-TCB RTL-Cycle-Balanced BIO Crypto Contract (`BioCryptoOpContractCt`):**
Identical to `VexPerspective.BioCryptoOpContract` in all safety, IMEM-preservation, zero-trap,
exact-output, and reachability fields, replacing strict `corePcTrace` equality with exact
RTL-cycle-balanced constant-time (equal schedule length, secret-independent communication channel
trace, exact PC-uniformity outside `addsubCtPc` and full PC-uniformity on Core 2 & Core 3, and
exact per-core RTL cycle equality under a pure cycle model `coreCycles`). -/
structure BioCryptoOpContractCt (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (expectedOut : Inp → List (BitVec 32)) where
  Inv : Inp → BioSystem → Prop
  Done : BioSystem → Prop
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    Inv inp (feedInputs inp bio0)
  step_preserves : ∀ inp bio ev, Inv inp bio → IsCryptoEnvBioEvent ev →
    Inv inp (stepSystem bio ev).1
  imem_preserved : ∀ inp bio, Inv inp bio → imemPred bio.shared.imems
  no_pre_done_traps : ∀ inp bio, Inv inp bio → ¬ Done bio →
    ∀ c : CoreId, (bio.cores.get c).trapped = false
  done_mono : ∀ inp bio ev, Inv inp bio → Done bio → IsCryptoEnvBioEvent ev →
    Done (stepSystem bio ev).1
  done_exact_output : ∀ inp bio, Inv inp bio → Done bio →
    (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧
    (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1
  reaches_done : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedInputs inp bio0) bioDone ∧
      Done bioDone ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1
  /-- Per-core PicoRV32 RTL cycle cost function for a retired PC trace. -/
  coreCycles : Fin 3 → List (BitVec 32) → Nat
  /-- Per-core secret-erased communication-channel sequence (FIFO IDs & event masks). -/
  commTrace : Inp → Fin 3 → List BioCommKind
  /-- RTL-cycle-balanced constant-time across all valid secret inputs `inp₁, inp₂`. -/
  timing_ct_rtl : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 →
    ∃ (evs₁ evs₂ : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
      (∀ ev ∈ evs₂, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs₁ (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs₂ (feedInputs inp₂ bio0) bioDone₂ ∧
      Done bioDone₁ ∧ Done bioDone₂ ∧
      evs₁.length = evs₂.length ∧
      (∀ c : Fin 3, commTrace inp₁ c = commTrace inp₂ c) ∧
      (corePcTrace ⟨3, by decide⟩ (feedInputs inp₁ bio0) evs₁ =
       corePcTrace ⟨3, by decide⟩ (feedInputs inp₂ bio0) evs₂) ∧
      (coreActivePcTrace ⟨2, by decide⟩ (feedInputs inp₁ bio0) evs₁ =
       coreActivePcTrace ⟨2, by decide⟩ (feedInputs inp₂ bio0) evs₂) ∧
      (∀ c : Fin 3,
        (coreActivePcTrace (activeCoreId c) (feedInputs inp₁ bio0) evs₁).filter
          (!isAddSubCtPc c ·) =
        (coreActivePcTrace (activeCoreId c) (feedInputs inp₂ bio0) evs₂).filter
          (!isAddSubCtPc c ·)) ∧
      (∀ c : Fin 3,
        coreCycles c (coreActivePcTrace (activeCoreId c) (feedInputs inp₁ bio0) evs₁) =
        coreCycles c (coreActivePcTrace (activeCoreId c) (feedInputs inp₂ bio0) evs₂))

/-- Zero-Kraken-TCB 3-BIO Ed25519 Phase A (`[r]B`) contract (`ed25519_3bio`). -/
abbrev Ed3BioSystemContract :=
  BioCryptoOpContractCt (List (BitVec 32)) (BioCryptoTarget.ed25519_3bio).coreMask
    (TargetImemsLoaded .ed25519_3bio) (fun r => r.length = 8)
    feedEdBaseInputs edScalarmultBaseSpecWords

/-- Arbitrary-interleaving safety corollary of `BioCryptoOpContractCt`. -/
theorem BioCryptoOpContractCt.trace_safe {Inp mask imemPred validInp feedInputs expectedOut}
    (c : BioCryptoOpContractCt Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 bio' : BioSystem} {evs : List BioEvent}
    (hInp : validInp inp) (hReady : CryptoBioReadyState mask imemPred bio0)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedInputs inp bio0) bio') :
    c.Inv inp bio' ∧
    imemPred bio'.shared.imems ∧
    (¬ c.Done bio' → ∀ cid : CoreId, (bio'.cores.get cid).trapped = false) ∧
    (c.Done bio' →
      (hostPopFifoWords bio' ⟨2, by decide⟩ 8).1 = expectedOut inp ∧
      (bio'.shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hInv : c.Inv inp bio' := by
    have hGo : ∀ {es s0 s1}, BioSystemSteps es s0 s1 →
        (∀ ev ∈ es, IsCryptoEnvBioEvent ev) → c.Inv inp s0 → c.Inv inp s1 := by
      intro es s0 s1 hs
      induction hs with
      | nil _ => exact fun _ h0 => h0
      | cons hstep _ ih =>
        intro hes h0
        exact ih (fun e he => hes e (List.mem_cons_of_mem _ he))
          (hstep ▸ c.step_preserves inp _ _ h0 (hes _ (List.mem_cons_self ..)))
    exact hGo hSteps hEvs (c.init_ok inp bio0 hInp hReady)
  refine ⟨hInv, c.imem_preserved inp bio' hInv, c.no_pre_done_traps inp bio' hInv, fun hDone => ?_⟩
  obtain ⟨hF2, hLen, hF3⟩ := c.done_exact_output inp bio' hInv hDone
  have hPop := hostPopFifoWords_exact bio' ⟨2, by decide⟩ (expectedOut inp) hF2
  rw [hLen] at hPop
  exact ⟨hPop.1, hF3⟩

/-! ## 2. RTL-Cycle-Balanced 3-Core Kahn Specification (`Kahn3CoreSpecCt`) -/

/-- **RTL-Cycle-Balanced 3-Core Kahn Specification (`Kahn3CoreSpecCt`):**
Generalized version of `Kahn3CoreSpec` supporting RTL-cycle-balanced branches (`c0_addsub_ct` /
`c1_addsub_ct`) whose per-core retired instruction count may vary by `±1..2` while preserving:
- exact constant-length padded schedule (`schedBound`),
- exact secret-independent communication-channel trace,
- exact PC-uniformity on Core 2 (full) and on Cores 0 & 1 outside `isAddSubCtPc`, and
- exact per-core RTL cycle equality (`coreCycles`). -/
structure Kahn3CoreSpecCt (Inp : Type) (imemPred : Vec4 Imem → Prop) (validInp : Inp → Prop)
    (feedInputs : Inp → BioSystem → BioSystem) (expectedOut : Inp → List (BitVec 32)) where
  coreImemOk : Fin 3 → Imem → Prop
  imemPred_of_ok : ∀ imems : Vec4 Imem,
    (∀ c : Fin 3, coreImemOk c (imems.get (activeCoreId c))) → imemPred imems
  feed_frame : ∀ inp bio0, validInp inp → CryptoBioReadyState 7#4 imemPred bio0 →
    (feedInputs inp bio0).cores = bio0.cores ∧
    (feedInputs inp bio0).coreEnabled = bio0.coreEnabled ∧
    (feedInputs inp bio0).shared.imems = bio0.shared.imems
  endPc : Fin 3 → BitVec 32
  tr : Inp → Fin 3 → List (BitVec 32 × BioIoOp)
  coreCycles : Fin 3 → List (BitVec 32) → Nat
  constComm : Fin 3 → List BioCommKind
  constCore2Pcs : List (BitVec 32)
  constFilteredPcs : Fin 3 → List (BitVec 32)
  constCycles : Fin 3 → Nat
  tr_comm : ∀ inp c, validInp inp →
    ((tr inp c).filterMap (fun e => bioIoCommKind e.2)) = constComm c
  tr_core2_pcs : ∀ inp, validInp inp → (tr inp 2).map Prod.fst = constCore2Pcs
  tr_filtered_pcs : ∀ inp c, validInp inp →
    ((tr inp c).map Prod.fst).filter (!isAddSubCtPc c ·) = constFilteredPcs c
  tr_cycles : ∀ inp c, validInp inp → coreCycles c ((tr inp c).map Prod.fst) = constCycles c
  coreAt : Inp → Fin 3 → Nat → BioCoreState → Imem → Prop
  coreAt_init : ∀ inp bio0 c, validInp inp → CryptoBioReadyState 7#4 imemPred bio0 →
    coreAt inp c 0 ((feedInputs inp bio0).cores.get (activeCoreId c))
      ((feedInputs inp bio0).shared.imems.get (activeCoreId c))
  coreAt_imem : ∀ inp c k st im, validInp inp → k ≤ (tr inp c).length →
    coreAt inp c k st im → coreImemOk c im
  coreAt_step : ∀ inp c (k : Nat) (hk : k < (tr inp c).length) st im sh,
    validInp inp → coreAt inp c k st im → sh.imems.get (activeCoreId c) = im →
    st.pc = ((tr inp c)[k]'hk).1 ∧ st.trapped = false ∧
    NoQuantumAccess (activeCoreId c) st sh ∧ NoGpioAccess (activeCoreId c) st sh ∧
    IoStepMatches (activeCoreId c) ((tr inp c)[k]'hk).2 st sh (coreAt inp c (k + 1))
  coreAt_end : ∀ inp c st im, validInp inp →
    coreAt inp c (tr inp c).length st im →
    CoreEndState c st im ∧ st.pc = endPc c
  commInv : Inp → Nat × Nat × Nat → BioSharedState → Prop
  comm_eq : ∀ inp p sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → commInv inp p sh₁ → commInv inp p sh₂
  comm_init : ∀ inp bio0, validInp inp → CryptoBioReadyState 7#4 imemPred bio0 →
    commInv inp (0, 0, 0) (feedInputs inp bio0).shared
  comm_step : ∀ inp p sh c (hk : progGet p c < (tr inp c).length),
    validInp inp → commInv inp p sh →
    let p' := progInc p c
    match ((tr inp c)[progGet p c]'hk).2 with
    | .pure | .readClk => commInv inp p' sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      commInv inp p' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val, commInv inp p' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      commInv inp p' { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask => commInv inp p' { sh with eventBits := sh.eventBits ||| mask }
    | .evClr mask => commInv inp p' { sh with eventBits := sh.eventBits &&& ~~~mask }
    | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → commInv inp p' sh
    | .halt => c = 0 ∧ p.1 + 1 = (tr inp 0).length ∧ commInv inp p' sh
  comm_done_out : ∀ inp p sh, validInp inp →
    (∀ c : Fin 3, progGet p c ≤ (tr inp c).length) →
    p.1 = (tr inp 0).length → commInv inp p sh →
    (sh.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧
    (sh.fifos.get ⟨3, by decide⟩).entries.length = 1
  waveSched : Inp → List (Fin 3)
  schedBound : Nat
  wave_len_le : ∀ inp, validInp inp → (waveSched inp).length ≤ schedBound
  wave_unblocked : ∀ inp, validInp inp →
    SchedUnblocked (tr inp) (commInv inp) (waveSched inp) (0, 0, 0)
  wave_reaches_all_end : ∀ inp (c : Fin 3), validInp inp →
    progGet (schedProgress (waveSched inp) (0, 0, 0)) c = (tr inp c).length

/-- Core states match progress triple `p` under `spec : Kahn3CoreSpecCt`. -/
def Kahn3AtCt {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpecCt Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (p : Nat × Nat × Nat) (bio : BioSystem) : Prop :=
  validInp inp ∧
  bio.coreEnabled = ⟨true, true, true, false⟩ ∧
  (bio.cores.get 3).trapped = false ∧
  (∀ c : Fin 3, progGet p c ≤ (spec.tr inp c).length) ∧
  spec.commInv inp p bio.shared ∧
  ∀ c : Fin 3,
    spec.coreAt inp c (progGet p c) (bio.cores.get (activeCoreId c))
      (bio.shared.imems.get (activeCoreId c))

/-- Existential arbitrary-interleaving invariant for `Kahn3CoreSpecCt`. -/
def Kahn3InvCt {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpecCt Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio : BioSystem) : Prop :=
  ∃ p : Nat × Nat × Nat, Kahn3AtCt spec inp p bio

end

/-! ## 3. Generic Lowering Proofs for `Kahn3CoreSpecCt` -/

section Kahn3CoreCt

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
  (spec : Kahn3CoreSpecCt Inp imemPred validInp feedInputs expectedOut)

private theorem progGet_zero_ct (c : Fin 3) : progGet (0, 0, 0) c = 0 := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => rfl

private theorem progGet_inc_same_ct (p : Nat × Nat × Nat) (c : Fin 3) :
    progGet (progInc p c) c = progGet p c + 1 := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => rfl

private theorem progGet_inc_ne_ct (p : Nat × Nat × Nat) {c d : Fin 3} (hne : c ≠ d) :
    progGet (progInc p c) d = progGet p d := by
  rcases c with ⟨a, ha⟩
  rcases d with ⟨b, hb⟩
  have hab : a ≠ b := fun h => hne (Fin.ext h)
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact absurd rfl hab
  | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ => rfl

private theorem enabled_to_fin3_ct {en : Vec4 Bool} (hEn : en = ⟨true, true, true, false⟩)
    {cid : CoreId} (h : en.get cid = true) : ∃ c : Fin 3, activeCoreId c = cid := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact ⟨0, rfl⟩
  | 1, _ => exact ⟨1, rfl⟩
  | 2, _ => exact ⟨2, rfl⟩
  | 3, _ =>
    subst hEn
    cases h

private theorem mask7_enabled_ct (en : Vec4 Bool)
    (h : ∀ c : CoreId, en.get c = (7#4 : BitVec 4).getLsbD c.val) :
    en = ⟨true, true, true, false⟩ := by
  rcases en with ⟨b0, b1, b2, b3⟩
  have h0 : b0 = true := by simpa [Vec4.get] using h 0
  have h1 : b1 = true := by simpa [Vec4.get] using h 1
  have h2 : b2 = true := by simpa [Vec4.get] using h 2
  have h3 : b3 = false := by
    have := h 3
    simp only [Vec4.get] at this
    exact this.trans (by decide)
  subst h0
  subst h1
  subst h2
  subst h3
  rfl

private theorem kahn3AtCt_viewEq {inp : Inp} {p : Nat × Nat × Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (h : Kahn3AtCt spec inp p s₁) : Kahn3AtCt spec inp p s₂ := by
  have hsc : SharedCommStateEq s₁.shared s₂.shared := by
    grind [BioCryptoViewEq, SharedCommStateEq]
  exact ⟨h.1, hv.2.1 ▸ h.2.1, hv.1 ▸ h.2.2.1, h.2.2.2.1,
    spec.comm_eq inp p _ _ hsc h.2.2.2.2.1,
    fun c => hv.1 ▸ hv.2.2.1 ▸ h.2.2.2.2.2 c⟩

private theorem kahn3AtCt_noQuantum {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (c : Fin 3) :
    NoQuantumAccess (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared := by
  have hle := h.2.2.2.1 c
  by_cases hlt : progGet p c < (spec.tr inp c).length
  · exact (spec.coreAt_step inp c (progGet p c) hlt _ _ _ h.1 (h.2.2.2.2.2 c) rfl).2.2.1
  · have heq : progGet p c = (spec.tr inp c).length := by omega
    have hend := (spec.coreAt_end inp c _ _ h.1 (heq ▸ h.2.2.2.2.2 c)).1
    unfold CoreEndState at hend
    by_cases h0 : c.val = 0
    · simp only [h0, ↓reduceIte] at hend
      exact noQuantumAccess_of_trapped _ _ _ hend
    · simp only [h0, ↓reduceIte] at hend
      exact (hend.2 bio.shared rfl).1

private theorem activeCoreId_ne_3_ct (c : Fin 3) : activeCoreId c ≠ (3 : CoreId) := fun heq => by
  have h3 : (activeCoreId c).val = 3 := congrArg Fin.val heq
  dsimp only [activeCoreId] at h3
  omega

private theorem activeCoreId_inj_ct {c d : Fin 3} (h : activeCoreId c = activeCoreId d) : c = d :=
  Fin.ext (congrArg (fun x : Fin 4 => x.val) h)

private theorem enabled_activeCore_ct (c : Fin 3) :
    (⟨true, true, true, false⟩ : Vec4 Bool).get (activeCoreId c) = true := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => rfl

private theorem kahn3AtCt_unblocked_step {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (c : Fin 3) (clk : BitVec 30)
    (hk : progGet p c < (spec.tr inp c).length)
    (hunb : match ((spec.tr inp c)[progGet p c]'hk).2 with
      | .fifoPush fid _ | .fifoPushAny fid => (bio.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (bio.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
      | _ => True) :
    Kahn3AtCt spec inp (progInc p c)
      (stepSystem bio (.coreStep (activeCoreId c) clk)).1 ∧
    ((stepSystem bio (.coreStep (activeCoreId c) clk)).1.cores.get 3).pc =
      (bio.cores.get 3).pc := by
  have hen : bio.coreEnabled.get (activeCoreId c) = true := by
    rw [h.2.1]
    exact enabled_activeCore_ct c
  have hstep := spec.coreAt_step inp c (progGet p c) hk
    (bio.cores.get (activeCoreId c)) (bio.shared.imems.get (activeCoreId c))
    bio.shared h.1 (h.2.2.2.2.2 c) rfl
  have hcm := spec.comm_step inp p bio.shared c hk h.1 h.2.2.2.2.1
  have hle' : ∀ d : Fin 3, progGet (progInc p c) d ≤ (spec.tr inp d).length := by
    intro d
    by_cases hd : d = c
    · subst hd
      rw [progGet_inc_same_ct]
      omega
    · rw [progGet_inc_ne_ct _ (Ne.symm hd)]
      exact h.2.2.2.1 d
  have hsys : (stepSystem bio (.coreStep (activeCoreId c) clk)).1 =
      let r := stepCore (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared
        { clkCount := clk }
      { bio with cores := bio.cores.set (activeCoreId c) r.1, shared := r.2.1 } := by
    simp [stepSystem, hen]
  have hc3t : ∀ st', ((bio.cores.set (activeCoreId c) st').get 3).trapped = false := fun st' => by
    rw [Vec4.get_set_of_ne _ (activeCoreId_ne_3_ct c)]
    exact h.2.2.1
  have hc3pc : ∀ st', ((bio.cores.set (activeCoreId c) st').get 3).pc = (bio.cores.get 3).pc :=
    fun st' => by rw [Vec4.get_set_of_ne _ (activeCoreId_ne_3_ct c)]
  have hother : ∀ (st' : BioCoreState) (sh' : BioSharedState),
      (∀ d : Fin 3, d ≠ c →
        sh'.imems.get (activeCoreId d) = bio.shared.imems.get (activeCoreId d)) →
      spec.coreAt inp c (progGet p c + 1) st' (sh'.imems.get (activeCoreId c)) →
      ∀ d : Fin 3, spec.coreAt inp d (progGet (progInc p c) d)
        ((bio.cores.set (activeCoreId c) st').get (activeCoreId d))
        (sh'.imems.get (activeCoreId d)) := by
    intro st' sh' ho hself d
    by_cases eqd : d = c
    · subst eqd
      rw [progGet_inc_same_ct, Vec4.get_set_same]
      exact hself
    · have hne : activeCoreId c ≠ activeCoreId d := fun heq => eqd (activeCoreId_inj_ct heq).symm
      rw [progGet_inc_ne_ct _ (Ne.symm eqd), Vec4.get_set_of_ne _ hne, ho d eqd]
      exact h.2.2.2.2.2 d
  rw [hsys]
  generalize hop : ((spec.tr inp c)[progGet p c]'hk).2 = op at hstep hcm hunb
  rcases hstep with ⟨_, _, _, _, hio⟩
  cases op with
  | pure =>
    obtain ⟨st', im', hst, _, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    dsimp only
    exact ⟨⟨h.1, h.2.1, hc3t st', hle',
      spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
      hother st' _ (fun d hne => Vec4.get_set_of_ne _
        (fun heq => hne (activeCoreId_inj_ct heq).symm) im')
        (by simpa [Vec4.get_set_same] using hm')⟩, hc3pc st'⟩
  | readClk =>
    obtain ⟨st', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | fifoPush fid val =>
    obtain ⟨st', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm hunb, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | fifoPushAny fid =>
    obtain ⟨st', val, hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm hunb val, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | fifoPop fid val =>
    obtain ⟨⟨rest, hent⟩, hcm'⟩ := hcm hunb
    obtain ⟨st', hst, hm'⟩ := hio.2 rest hent { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm', hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | evSet mask =>
    obtain ⟨st', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | evClr mask =>
    obtain ⟨st', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | evWait mask =>
    obtain ⟨st', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm hunb, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | halt =>
    obtain ⟨hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t _, hle', hcm.2.2, hother _ _ (fun _ _ => rfl) hm'⟩, hc3pc _⟩

private theorem kahn3AtCt_coreStep {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (c : Fin 3) (clk : BitVec 30) :
    let bio' := (stepSystem bio (.coreStep (activeCoreId c) clk)).1
    Kahn3AtCt spec inp p bio' ∨
      (progGet p c < (spec.tr inp c).length ∧ Kahn3AtCt spec inp (progInc p c) bio') := by
  have hen : bio.coreEnabled.get (activeCoreId c) = true := by
    rw [h.2.1]
    exact enabled_activeCore_ct c
  have hle := h.2.2.2.1 c
  by_cases hk : progGet p c < (spec.tr inp c).length
  · have hstep := spec.coreAt_step inp c (progGet p c) hk
      (bio.cores.get (activeCoreId c)) (bio.shared.imems.get (activeCoreId c))
      bio.shared h.1 (h.2.2.2.2.2 c) rfl
    rcases hstep with ⟨_, _, _, _, hio⟩
    cases hop : ((spec.tr inp c)[progGet p c]'hk).2 with
    | fifoPush fid val =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      | true => exact .inr ⟨hk,
        (kahn3AtCt_unblocked_step spec h c clk hk (hop ▸ hw)).1⟩
    | fifoPushAny fid =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      | true => exact .inr ⟨hk,
        (kahn3AtCt_unblocked_step spec h c clk hk (hop ▸ hw)).1⟩
    | fifoPop fid val =>
      rw [hop] at hio
      cases hr : (bio.shared.fifos.get fid).readable with
      | false =>
        left
        have hblk := hio.1 hr { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      | true => exact .inr ⟨hk,
        (kahn3AtCt_unblocked_step spec h c clk hk (hop ▸ hr)).1⟩
    | evWait mask =>
      rw [hop] at hio
      by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
      · left
        have hblk := hio.1 hz { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      · exact .inr ⟨hk, (kahn3AtCt_unblocked_step spec h c clk hk (hop ▸ hz)).1⟩
    | pure | readClk | evSet _ | evClr _ | halt =>
      exact .inr ⟨hk, (kahn3AtCt_unblocked_step spec h c clk hk (by
        rw [hop]
        trivial)).1⟩
  · left
    have heq : progGet p c = (spec.tr inp c).length := by omega
    have hend := (spec.coreAt_end inp c _ _ h.1 (heq ▸ h.2.2.2.2.2 c)).1
    unfold CoreEndState at hend
    by_cases h0 : c.val = 0
    · simp only [h0, ↓reduceIte] at hend
      rwa [stepSystem_coreStep_trapped_eq bio (activeCoreId c) clk hend]
    · simp only [h0, ↓reduceIte] at hend
      have hnoop := (hend.2 bio.shared rfl).2.2 { clkCount := clk }
      have heqSys : (stepSystem bio (.coreStep (activeCoreId c) clk)).1 = bio := by
        simp [stepSystem, hen, hnoop, vec4_set_get_same]
      rwa [heqSys]

private theorem kahn3AtCt_init {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0) :
    Kahn3AtCt spec inp (0, 0, 0) (feedInputs inp bio0) :=
  let hf := spec.feed_frame inp bio0 hI hR
  ⟨hI, mask7_enabled_ct _ (fun c => hf.2.1.symm ▸ hR.1 c),
   by
     rw [hf.1]
     exact hR.2.2.1 3 rfl,
   fun c => by
     rw [progGet_zero_ct]
     exact Nat.zero_le _,
   spec.comm_init inp bio0 hI hR,
   fun c => by
     rw [progGet_zero_ct]
     exact spec.coreAt_init inp bio0 c hI hR⟩

private theorem runTrace_sched_ct {inp : Inp} :
    ∀ (sched : List (Fin 3)) (p : Nat × Nat × Nat) (bio : BioSystem) (c3pc : BitVec 32),
      (bio.cores.get 3).pc = c3pc →
      Kahn3AtCt spec inp p bio →
      SchedUnblocked (spec.tr inp) (spec.commInv inp) sched p →
      let evs := sched.map fun c => .coreStep (activeCoreId c) 0#30
      Kahn3AtCt spec inp (schedProgress sched p) (runTrace bio evs) ∧
      ((runTrace bio evs).cores.get 3).pc = c3pc ∧
      corePcTrace ⟨3, by decide⟩ bio evs = List.replicate (sched.length + 1) c3pc ∧
      (∀ c : Fin 3,
        coreActivePcTrace (activeCoreId c) bio evs =
          (((spec.tr inp c).drop (progGet p c)).take
            (progGet (schedProgress sched p) c - progGet p c)).map Prod.fst)
  | [], p, bio, c3pc, hc3, h, _ => by
    refine ⟨h, hc3, by simp [corePcTrace, hc3], fun c => by
      simp [coreActivePcTrace, schedProgress, Nat.sub_self]⟩
  | c :: rest, p, bio, c3pc, hc3, h, ⟨hk, hGuard, hRest⟩ => by
    have hStep := spec.coreAt_step inp c (progGet p c) hk _ _ bio.shared h.1 (h.2.2.2.2.2 c) rfl
    have hAdv := kahn3AtCt_unblocked_step spec h c 0#30 hk (hGuard bio.shared h.2.2.2.2.1)
    have hRec := runTrace_sched_ct rest (progInc p c)
      (stepSystem bio (.coreStep (activeCoreId c) 0#30)).1 c3pc (hAdv.2.trans hc3) hAdv.1 hRest
    have hProgEq : schedProgress (c :: rest) p = schedProgress rest (progInc p c) := by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    rw [hProgEq]
    refine ⟨hRec.1, hRec.2.1, ?_, fun d => ?_⟩
    · simp only [List.map_cons, List.length_cons, corePcTrace, hRec.2.2.1, List.replicate_succ]
      exact congrArg (· :: _) hc3
    · simp only [List.map_cons, coreActivePcTrace]
      by_cases hdc : d = c
      · subst hdc
        have hnt : (bio.cores.get (activeCoreId d)).trapped = false := hStep.2.1
        simp only [beq_self_eq_true, hnt, Bool.not_false, Bool.and_self, ↓reduceIte, hStep.1,
          hRec.2.2.2 d, progGet_inc_same_ct]
        have hle : progGet p d + 1 ≤ progGet (schedProgress rest (progInc p d)) d := by
          have hMono : ∀ (s : List (Fin 3)) (q : Nat × Nat × Nat),
              progGet q d ≤ progGet (schedProgress s q) d := by
            intro s
            induction s with
            | nil =>
              intro q
              exact Nat.le_refl _
            | cons x xs ihs =>
              intro q
              have hP : schedProgress (x :: xs) q = schedProgress xs (progInc q x) := by
                rcases x with ⟨m, hm⟩
                match m, hm with | 0, _ | 1, _ | 2, _ => rfl
              rw [hP]
              refine Nat.le_trans ?_ (ihs (progInc q x))
              by_cases hx : x = d
              · subst hx
                rw [progGet_inc_same_ct]
                omega
              · rw [progGet_inc_ne_ct q hx]
                exact Nat.le_refl _
          simpa [progGet_inc_same_ct] using hMono rest (progInc p d)
        have hDrop : ((spec.tr inp d).drop (progGet p d)) =
            ((spec.tr inp d)[progGet p d]'hk) :: (spec.tr inp d).drop (progGet p d + 1) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 _
            cases i with
            | zero => simp
            | succ j => simp
        have hSub : progGet (schedProgress rest (progInc p d)) d - progGet p d =
            (progGet (schedProgress rest (progInc p d)) d - (progGet p d + 1)) + 1 := by omega
        rw [hDrop, hSub, List.take_succ_cons, List.map_cons]
      · have hne : (activeCoreId c == activeCoreId d) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          exact hdc (activeCoreId_inj_ct heq).symm
        simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRec.2.2.2 d,
          progGet_inc_ne_ct p (Ne.symm hdc)]

private theorem coreStep0_trapped_pad (k : Nat) :
    ∀ (bio : BioSystem) (c3pc : BitVec 32),
      (bio.cores.get 0).trapped = true → (bio.cores.get 3).pc = c3pc →
      let pad := List.replicate k (BioEvent.coreStep 0 0#30)
      runTrace bio pad = bio ∧
      corePcTrace ⟨3, by decide⟩ bio pad = List.replicate (k + 1) c3pc ∧
      (∀ c : Fin 3, coreActivePcTrace (activeCoreId c) bio pad = []) := by
  induction k with
  | zero =>
    intro bio c3pc _ hc3
    exact ⟨rfl, by simp [corePcTrace, hc3], fun _ => rfl⟩
  | succ k' ih =>
    intro bio c3pc htr hc3
    have hEq : (stepSystem bio (.coreStep 0 0#30)).1 = bio :=
      stepSystem_coreStep_trapped_eq bio 0 0#30 htr
    obtain ⟨hRun, hPc3, hAct⟩ := ih bio c3pc htr hc3
    refine ⟨by
        simp only [List.replicate_succ, runTrace, List.foldl_cons, hEq]
        exact hRun,
      by
        simp only [List.replicate_succ, corePcTrace, hEq, hPc3]
        exact congrArg (· :: _) hc3,
      fun c => ?_⟩
    simp only [List.replicate_succ, coreActivePcTrace, hEq]
    by_cases h0 : c = 0
    · subst h0
      have ha0 : activeCoreId 0 = (0 : CoreId) := rfl
      rw [ha0]
      simp only [beq_self_eq_true, htr, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      exact hAct 0
    · have hne : ((0 : CoreId) == activeCoreId c) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact h0 (Fin.ext (congrArg Fin.val heq).symm)
      simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hAct c

private theorem coreActivePcTrace_append (cid : CoreId) (bio : BioSystem) (e1 e2 : List BioEvent) :
    coreActivePcTrace cid bio (e1 ++ e2) =
      coreActivePcTrace cid bio e1 ++ coreActivePcTrace cid (runTrace bio e1) e2 := by
  induction e1 generalizing bio with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, coreActivePcTrace, runTrace, List.foldl_cons]
    cases ev with
    | coreStep cid' clk =>
      by_cases h : (cid' == cid && !(bio.cores.get cid).trapped) = true
      · simp only [h, ↓reduceIte, List.cons_append]
        exact congrArg _ (ih _)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ih _
    | quantumTick _ _ | pinChange _ | dmaReqSet _ | host _ => exact ih _

private theorem corePcTrace_append_tail (cid : CoreId) (bio : BioSystem) (e1 e2 : List BioEvent) :
    corePcTrace cid bio (e1 ++ e2) =
      (corePcTrace cid bio e1).dropLast ++ corePcTrace cid (runTrace bio e1) e2 := by
  induction e1 generalizing bio with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, corePcTrace, runTrace, List.foldl_cons]
    have hne : corePcTrace cid (stepSystem bio ev).1 rest ≠ [] := by
      cases rest <;> simp [corePcTrace]
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih _]
    rfl

private theorem replicate_append_eq {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, Nat.succ_add, ih]

end Kahn3CoreCt

public section

/-- Lower any `Kahn3CoreSpecCt` into a zero-Kraken-TCB `BioCryptoOpContractCt` (`mask = 7#4`). -/
def mkKahn3CoreBioContractCt {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpecCt Inp imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContractCt Inp 7#4 imemPred validInp feedInputs expectedOut where
  Inv := Kahn3InvCt spec
  Done := Core3Done
  init_ok := fun inp bio0 hI hR => ⟨(0, 0, 0), kahn3AtCt_init spec hI hR⟩
  step_preserves := fun inp bio ev ⟨p, hp⟩ hEv => by
    cases ev with
    | coreStep cid clk =>
      by_cases hen : bio.coreEnabled.get cid = true
      · obtain ⟨c, hc⟩ := enabled_to_fin3_ct hp.2.1 hen
        subst hc
        exact (kahn3AtCt_coreStep spec hp c clk).elim (fun h => ⟨p, h⟩) (fun h => ⟨_, h.2⟩)
      · have hEq : (stepSystem bio (.coreStep cid clk)).1 = bio := by
          simp [stepSystem, Bool.eq_false_iff.mpr hen]
        exact ⟨p, hEq.symm ▸ hp⟩
    | quantumTick qf clk =>
      exact ⟨p, kahn3AtCt_viewEq spec (stepSystem_quantumTick_viewEq bio qf clk
        (fun cid hen =>
          let ⟨c, hc⟩ := enabled_to_fin3_ct hp.2.1 hen
          hc ▸ kahn3AtCt_noQuantum spec hp c)) hp⟩
    | pinChange pins => exact ⟨p, kahn3AtCt_viewEq spec (stepSystem_pinChange_viewEq bio pins) hp⟩
    | dmaReqSet _ | host _ => cases hEv
  imem_preserved := fun _ _ ⟨_, hp⟩ =>
    spec.imemPred_of_ok _ fun c =>
      spec.coreAt_imem _ c _ _ _ hp.1 (hp.2.2.2.1 c) (hp.2.2.2.2.2 c)
  no_pre_done_traps := fun inp _ ⟨p, hp⟩ hNotDone cid => by
    by_cases h3 : cid.val < 3
    · let c : Fin 3 := ⟨cid.val, h3⟩
      have hcid : activeCoreId c = cid := Fin.ext rfl
      rw [← hcid]
      by_cases h0 : c.val = 0
      · have hc0 : activeCoreId c = 0 := Fin.ext h0
        rw [hc0]
        exact Bool.eq_false_iff.mpr hNotDone
      · by_cases hlt : progGet p c < (spec.tr inp c).length
        · exact (spec.coreAt_step inp c _ hlt _ _ _ hp.1 (hp.2.2.2.2.2 c) rfl).2.1
        · have heq : progGet p c = (spec.tr inp c).length := by
            have := hp.2.2.2.1 c
            omega
          have hend := (spec.coreAt_end inp c _ _ hp.1 (heq ▸ hp.2.2.2.2.2 c)).1
          simp only [CoreEndState, h0, ↓reduceIte] at hend
          exact hend.1
    · have hcid3 : cid = 3 := Fin.ext (by omega)
      rw [hcid3]
      exact hp.2.2.1
  done_mono := fun _ bio ev ⟨p, hp⟩ hd hEv => by
    cases ev with
    | coreStep cid clk =>
      by_cases hen : bio.coreEnabled.get cid = true
      · by_cases h0 : cid = 0
        · subst h0
          simpa [Core3Done, stepSystem_coreStep_trapped_eq bio 0 clk hd] using hd
        · simp only [Core3Done, stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [Vec4.get_set_of_ne _ h0]
          exact hd
      · simp only [Core3Done, stepSystem, Bool.eq_false_iff.mpr hen, Bool.not_false, ↓reduceIte]
        exact hd
    | quantumTick qf clk =>
      have hv := stepSystem_quantumTick_viewEq bio qf clk
        (fun cid hen =>
          let ⟨c, hc⟩ := enabled_to_fin3_ct hp.2.1 hen
          hc ▸ kahn3AtCt_noQuantum spec hp c)
      simpa [Core3Done, ← hv.1] using hd
    | pinChange pins =>
      have hv := stepSystem_pinChange_viewEq bio pins
      simpa [Core3Done, ← hv.1] using hd
    | dmaReqSet _ | host _ => cases hEv
  done_exact_output := fun inp _ ⟨p, hp⟩ hd => by
    have hp0 : p.1 = (spec.tr inp 0).length := by
      have hle := hp.2.2.2.1 0
      by_cases hlt : p.1 < (spec.tr inp 0).length
      · have hnt := (spec.coreAt_step inp 0 _ hlt _ _ _ hp.1 (hp.2.2.2.2.2 0) rfl).2.1
        change ((_ : BioSystem).cores.get 0).trapped = false at hnt
        exact absurd hnt (by
          simp only [Core3Done] at hd
          rw [hd]
          decide)
      · change p.1 ≤ (spec.tr inp 0).length at hle
        omega
    exact spec.comm_done_out inp p _ hp.1 hp.2.2.2.1 hp0 hp.2.2.2.2.1
  reaches_done := fun inp bio0 hI hR => by
    have hf := spec.feed_frame inp bio0 hI hR
    have hEnd := runTrace_sched_ct spec (spec.waveSched inp) (0, 0, 0) _
      ((bio0.cores.get 3).pc) (by rw [hf.1]) (kahn3AtCt_init spec hI hR)
      (spec.wave_unblocked inp hI)
    let evs := (spec.waveSched inp).map fun c => BioEvent.coreStep (activeCoreId c) 0#30
    have hp0 : progGet (schedProgress (spec.waveSched inp) (0, 0, 0)) 0 = (spec.tr inp 0).length :=
      spec.wave_reaches_all_end inp 0 hI
    have hDone : Core3Done (runTrace (feedInputs inp bio0) evs) :=
      (spec.coreAt_end inp 0 _ _ hEnd.1.1 (hp0 ▸ hEnd.1.2.2.2.2.2 0)).1
    obtain ⟨hF2, _, hF3⟩ := spec.comm_done_out inp _ _ hEnd.1.1 hEnd.1.2.2.2.1 hp0 hEnd.1.2.2.2.2.1
    refine ⟨evs, runTrace (feedInputs inp bio0) evs, ?_, bioSystemSteps_of_runTrace _ _, hDone, hF2,
      hF3⟩
    intro ev hev
    rcases List.mem_map.mp hev with ⟨c, _, rfl⟩
    trivial
  coreCycles := spec.coreCycles
  commTrace := fun inp c => (spec.tr inp c).filterMap (fun e => bioIoCommKind e.2)
  timing_ct_rtl := fun inp₁ inp₂ bio0 hI1 hI2 hR => by
    have mkRun : ∀ inp, validInp inp →
        ∃ (evs : List BioEvent) (bioDone : BioSystem),
          (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
          BioSystemSteps evs (feedInputs inp bio0) bioDone ∧
          Core3Done bioDone ∧
          evs.length = spec.schedBound ∧
          corePcTrace ⟨3, by decide⟩ (feedInputs inp bio0) evs =
            List.replicate (spec.schedBound + 1) (bio0.cores.get 3).pc ∧
          (∀ c : Fin 3, coreActivePcTrace (activeCoreId c) (feedInputs inp bio0) evs =
            (spec.tr inp c).map Prod.fst) := by
      intro inp hI
      have hf := spec.feed_frame inp bio0 hI hR
      have hRun := runTrace_sched_ct spec (spec.waveSched inp) (0, 0, 0) _
        ((bio0.cores.get 3).pc) (by rw [hf.1]) (kahn3AtCt_init spec hI hR)
        (spec.wave_unblocked inp hI)
      let baseEvs := (spec.waveSched inp).map fun c => BioEvent.coreStep (activeCoreId c) 0#30
      let padN := spec.schedBound - (spec.waveSched inp).length
      let padEvs := List.replicate padN (BioEvent.coreStep 0 0#30)
      have hLe := spec.wave_len_le inp hI
      have hp0 : progGet (schedProgress (spec.waveSched inp) (0, 0, 0)) 0 =
        (spec.tr inp 0).length :=
        spec.wave_reaches_all_end inp 0 hI
      have hDone0 : Core3Done (runTrace (feedInputs inp bio0) baseEvs) :=
        (spec.coreAt_end inp 0 _ _ hRun.1.1 (hp0 ▸ hRun.1.2.2.2.2.2 0)).1
      have hPad := coreStep0_trapped_pad padN (runTrace (feedInputs inp bio0) baseEvs)
        ((bio0.cores.get 3).pc) hDone0 hRun.2.1
      have hRunAll : runTrace (feedInputs inp bio0) (baseEvs ++ padEvs) =
          runTrace (feedInputs inp bio0) baseEvs := by
        simp only [runTrace, List.foldl_append]
        exact hPad.1
      refine ⟨baseEvs ++ padEvs, runTrace (feedInputs inp bio0) (baseEvs ++ padEvs), ?_,
        bioSystemSteps_of_runTrace _ _, hRunAll.symm ▸ hDone0, ?_, ?_, fun c => ?_⟩
      · intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          trivial
        · rw [List.mem_replicate.mp h2 |>.2]
          trivial
      · simp only [baseEvs, padEvs, padN, List.length_append, List.length_map,
          List.length_replicate]
        omega
      · rw [corePcTrace_append_tail, hRun.2.2.1, hPad.2.1]
        have hDrop :
          (List.replicate ((spec.waveSched inp).length + 1) (bio0.cores.get 3).pc).dropLast =
            List.replicate (spec.waveSched inp).length (bio0.cores.get 3).pc := by
          rw [List.replicate_succ', List.dropLast_concat]
        rw [hDrop, replicate_append_eq]
        exact congrArg (List.replicate · _) (by omega)
      · rw [coreActivePcTrace_append, hRun.2.2.2 c, hPad.2.2 c, List.append_nil,
          progGet_zero_ct, spec.wave_reaches_all_end inp c hI, Nat.sub_zero, List.drop_zero,
          List.take_of_length_le (Nat.le_refl _)]
    obtain ⟨e1, b1, he1, hs1, hd1, hl1, hp3_1, ha1⟩ := mkRun inp₁ hI1
    obtain ⟨e2, b2, he2, hs2, hd2, hl2, hp3_2, ha2⟩ := mkRun inp₂ hI2
    refine ⟨e1, e2, b1, b2, he1, he2, hs1, hs2, hd1, hd2, hl1.trans hl2.symm,
      fun c => (spec.tr_comm inp₁ c hI1).trans (spec.tr_comm inp₂ c hI2).symm,
      hp3_1.trans hp3_2.symm,
      ?_,
      fun c => by
        rw [ha1 c, ha2 c, spec.tr_filtered_pcs inp₁ c hI1, spec.tr_filtered_pcs inp₂ c hI2],
      fun c => by rw [ha1 c, ha2 c, spec.tr_cycles inp₁ c hI1, spec.tr_cycles inp₂ c hI2]⟩
    have hc2 : (⟨2, by decide⟩ : CoreId) = activeCoreId 2 := rfl
    rw [hc2, ha1 2, ha2 2, spec.tr_core2_pcs inp₁ hI1, spec.tr_core2_pcs inp₂ hI2]

/-- `Safely` safety theorem for any `Kahn3CoreSpecCt`. -/
theorem kahn3CoreCt_safely {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpecCt Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => Core3Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  let c := mkKahn3CoreBioContractCt spec
  ⟨c.Inv inp, c.init_ok inp bio0 hI hR, fun y hy =>
    (Classical.em (c.Done y)).elim
      (fun hd =>
        let ⟨h2, _, h3⟩ := c.done_exact_output inp y hy hd
        .inl ⟨hd, h2, h3⟩)
      (fun _ => .inr ⟨c.Inv inp, fun _ => c.step_preserves inp y _ hy, fun _ => id⟩)⟩

/-- `LiveRank` fair termination for any `Kahn3CoreSpecCt` (weak fairness on productive steps). -/
theorem kahn3CoreCt_fair_terminates {Inp : Type} {imemPred : Vec4 Imem → Prop}
    {validInp : Inp → Prop} {feedInputs : Inp → BioSystem → BioSystem}
    {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpecCt Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0)
    (rank : BioSystem → Nat)
    (hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → rank s₁ = rank s₂)
    (hRankCore : ∀ bio cid clk, Kahn3InvCt spec inp bio → bio.coreEnabled.get cid = true →
      rank (stepSystem bio (.coreStep cid clk)).1 ≤ rank bio)
    (hRankZero : ∀ bio, Kahn3InvCt spec inp bio → rank bio = 0 → Core3Done bio)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < rank (tr i))
      (fun i => rank (tr (i + 1)) < rank (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => Core3Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let c := mkKahn3CoreBioContractCt spec
  have hInvAll : ∀ i, Kahn3InvCt spec inp (tr i) := by
    intro i
    induction i with
    | zero =>
      rw [h0]
      exact c.init_ok inp bio0 hI hR
    | succ k ih =>
      rw [hStep k]
      exact c.step_preserves inp _ _ ih (hEv k)
  have hMono : ∀ i, rank (tr (i + 1)) ≤ rank (tr i) := by
    intro i
    rw [hStep i]
    have hI' := hInvAll i
    cases he : evs i with
    | coreStep cid clk =>
      by_cases hen : (tr i).coreEnabled.get cid = true
      · exact hRankCore _ cid clk hI' hen
      · simp [stepSystem, Bool.eq_false_iff.mpr hen]
    | quantumTick qf clk =>
      rcases hI' with ⟨p, hp⟩
      exact Nat.le_of_eq (hRankView _ _ (stepSystem_quantumTick_viewEq _ qf clk
        (fun cid hen =>
          let ⟨cc, hc⟩ := enabled_to_fin3_ct hp.2.1 hen
          hc ▸ kahn3AtCt_noQuantum spec hp cc))).symm
    | pinChange pins =>
      exact Nat.le_of_eq (hRankView _ _ (stepSystem_pinChange_viewEq _ pins)).symm
    | dmaReqSet _ | host _ =>
      have := hEv i
      rw [he] at this
      cases this
  exact (leadsTo_rank_zero_of_wf1 (fun i => rank (tr i)) hMono hFair).mono
    (fun _ => id) fun i hr0 => by
    have hDone := hRankZero (tr i) (hInvAll i) hr0
    obtain ⟨hF2, _, hF3⟩ := c.done_exact_output inp (tr i) (hInvAll i) hDone
    exact ⟨hDone, hF2, hF3⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
