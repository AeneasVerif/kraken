/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnNet
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine

/-!
# End-to-End 3-Core Ed25519 BIO Verification (`Ed25519_3Bio.EndToEnd`)

Zero-hypothesis, zero-`.host _`, zero-Kraken-TCB end-to-end verification of the linked 3-core
Baochip-1x BIO Ed25519 Phase-A (`[r]B`) firmware (`ed25519_3core_c0`, `ed25519_3core_c1`,
`ed25519_3core_c2`, `coreEnabled = 7#4`):

1. **Concrete Non-Vacuity Witness (`ed3ReadyBioInit`, `ed25519_3bio_init_exists`):**
   Constructs a concrete 3-core `BioSystem` satisfying `CryptoBioReadyState 7#4
   (TargetImemsLoaded .ed25519_3bio)` together with `CoreBoundaryRel` on all 3 active cores for
   fabricated `1,202`-FF Quartz `qPicoRv32`.
2. **`ed25519_3bio_kahnSpec` & `ed25519_3bio_contract : Ed3BioSystemContract`:**
   Complete arbitrary-interleaving 3-core Kahn specification & `BioCryptoOpContractCt` connecting
   `ed3_core_full_exec`, `ed3IoInv_*`, `ed3CoreTrace_ct_all`, and `ed3Run_outWords_eq_spec`.
3. **Constructive `.coreStep`-Only Correctness & Safety (`ed25519_3bio_end_to_end`,
   `ed25519_3bio_end_to_end_bytes`, `ed25519_3bio_trace_safe`, `ed25519_3bio_safely`):**
   Zero `.host _` events, zero SafeGCD assumptions, refining `Ed25519.edScalarmultBaseSpec`.
4. **Universal Deadlock-Freedom & Per-Core Scheduler-Fair Liveness (`ed25519_3bio_kahn_progress`,
   `ed25519_3bio_fair_terminates_of_coreFair`):**
   Derives `LeadsTo` termination directly from per-core scheduler fairness
   (`ActiveCoresFair evs 7#4`) via `ed3IoInv_progress` without any rank-fairness hypothesis.
5. **Constant-Time & Exact `qPicoRv32` (`RtlCycleSoundness`) Cycle Alignment:**
   `ed25519_3bio_constant_time`, `ed25519_3bio_core2_exact_rtl_cycles_indep` (0-cycle delta on
   Core 2), and `ed25519_3bio_addsub_ct_exact_rtl_cycles` (honest exact `qPicoRv32` cycle counts
   `356/352` on `c0_addsub_ct` and `353/355` on `c1_addsub_ct`).
6. **Fabricated `1,202`-FF Quartz `qPicoRv32` Per-Core Lift (`ed25519_3bio_qPicoRv32_core_lift`):**
   Instantiates `bioCoreSteps_to_qPicoRv32_crypto` onto all 3 active cores `c : Fin 3` from any
   reachable `ed25519_3bio` `BioSystem` state under arbitrary `BusLive readys` wait states.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open Kraken
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Per-Core Scheduler Fairness Predicates & Concrete Non-Vacuity Witness -/

/-- Per-core scheduler fairness: core `cid` executes `.coreStep cid _` infinitely often. -/
def CoreFair (evs : Nat → BioEvent) (cid : CoreId) : Prop :=
  ∀ n, ∃ j ≥ n, ∃ clk, evs j = .coreStep cid clk

/-- Multi-core scheduler fairness: every core enabled in `activeMask` satisfies `CoreFair`. -/
def ActiveCoresFair (evs : Nat → BioEvent) (activeMask : BitVec 4) : Prop :=
  ∀ cid : CoreId, activeMask.getLsbD cid.val = true → CoreFair evs cid

/-- Load a word list into a fresh `BioIsa.Imem` at sequential word indices `0..ws.length - 1`. -/
def ed3ImemOfWords (ws : List (BitVec 32)) : Imem :=
  ⟨ws.zipIdx.map fun (w, i) => (BitVec.ofNat 10 i, w)⟩

/-- Concrete ready 3-core `BioSystem` loaded with `ed25519_3core_c{0,1,2}` on cores `0..2`. -/
def ed3ReadyBioInit : BioSystem :=
  let cRst : BioCoreState := BioCoreState.reset { regs := { ({} : BioRegs) with X2 := 0#32 } }
  { cores := Vec4.replicate cRst
    coreEnabled := ⟨true, true, true, false⟩
    quantumEpoch := Vec4.replicate 0
    shared :=
      { fifos := ⟨{}, {}, {}, {}⟩
        imems := ⟨ed3ImemOfWords (imemWordsOfImage ed25519_3core_c0),
                  ed3ImemOfWords (imemWordsOfImage ed25519_3core_c1),
                  ed3ImemOfWords (imemWordsOfImage ed25519_3core_c2), {}⟩ } }

end

/-! ## 2. Private Initialization, IMEM, and Indexed-Core Helpers -/

section InitHelpers

private theorem lookup_zipIdx_map (ws : List (BitVec 32)) :
    ∀ (base i : Nat) (hi : i < ws.length), base + ws.length ≤ 1024 →
      List.lookup (BitVec.ofNat 10 (base + i))
        ((ws.zipIdx base).map fun (w, j) => (BitVec.ofNat 10 j, w)) =
      some (ws[i]'hi) := by
  induction ws with
  | nil => intro _ _ hi _; cases hi
  | cons hd tl ih =>
    intro base i hi hfit
    simp only [List.zipIdx_cons, List.map_cons, List.lookup]
    cases i with
    | zero =>
      simp only [Nat.add_zero, beq_self_eq_true, List.getElem_cons_zero]
    | succ k =>
      have hne : (BitVec.ofNat 10 (base + (k + 1)) == BitVec.ofNat 10 base) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have hv := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hv
        simp only [List.length_cons] at hi hfit
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      simp only [hne, List.getElem_cons_succ]
      have hidx : base + (k + 1) = (base + 1) + k := by omega
      rw [hidx]
      exact ih (base + 1) k (Nat.lt_of_succ_lt_succ hi)
        (by simp only [List.length_cons] at hfit; omega)

private theorem imemWords_fit_1024 (c : Fin 3) :
    (imemWordsOfImage (imgOfCore c)).length ≤ 1024 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact (by decide +kernel : (imemWordsOfImage ed25519_3core_c0).length ≤ 1024)
  | 1, _ => exact (by decide +kernel : (imemWordsOfImage ed25519_3core_c1).length ≤ 1024)
  | 2, _ => exact (by decide +kernel : (imemWordsOfImage ed25519_3core_c2).length ≤ 1024)

private theorem imemMatchesImage_of_ed3ImemOfWords (c : Fin 3) :
    ImemMatchesImage (ed3ImemOfWords (imemWordsOfImage (imgOfCore c))) (imgOfCore c) := by
  intro i hi
  have hfit := imemWords_fit_1024 c
  unfold ed3ImemOfWords WordMem.readWord
  have hlu := lookup_zipIdx_map (imemWordsOfImage (imgOfCore c)) 0 i hi (by omega)
  simp only [Nat.zero_add] at hlu
  rw [hlu]

private theorem targetImems_ed25519_3bio_of_ok (imems : Vec4 Imem)
    (h : ∀ c : Fin 3, ImemMatchesImage (imems.get (activeCoreId c)) (imgOfCore c)) :
    TargetImemsLoaded .ed25519_3bio imems := by
  intro cid img hImg
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => cases hImg; exact h 0
  | 1, _ => cases hImg; exact h 1
  | 2, _ => cases hImg; exact h 2
  | 3, _ => cases hImg

private theorem imemMatchesImage_of_target (imems : Vec4 Imem)
    (h : TargetImemsLoaded .ed25519_3bio imems) (c : Fin 3) :
    ImemMatchesImage (imems.get (activeCoreId c)) (imgOfCore c) := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h 0 ed25519_3core_c0 rfl
  | 1, _ => exact h 1 ed25519_3core_c1 rfl
  | 2, _ => exact h 2 ed25519_3core_c2 rfl

private theorem ed3ReadyBioInit_ready :
    CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) ed3ReadyBioInit := by
  refine ⟨fun cid => ?_, fun cid hmask => ?_, fun cid _ => ?_, fun f => ?_, rfl, rfl, ?_⟩
  · rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [ed3ReadyBioInit, Vec4.get]
      decide
  · rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | 3, _ =>
      dsimp only at hmask
      exact absurd hmask (by decide)
  · rcases cid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · rcases f with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · exact targetImems_ed25519_3bio_of_ok _ fun c => by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact imemMatchesImage_of_ed3ImemOfWords 0
      | 1, _ => exact imemMatchesImage_of_ed3ImemOfWords 1
      | 2, _ => exact imemMatchesImage_of_ed3ImemOfWords 2

private theorem ed3_word0_val (c : Fin 3) :
    (imemWordsOfImage (imgOfCore c))[0]'(by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact (by decide +kernel : 0 < (imemWordsOfImage ed25519_3core_c0).length)
      | 1, _ => exact (by decide +kernel : 0 < (imemWordsOfImage ed25519_3core_c1).length)
      | 2, _ => exact (by decide +kernel : 0 < (imemWordsOfImage ed25519_3core_c2).length)) =
    0x00001137#32 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact (by decide +kernel :
      (imemWordsOfImage ed25519_3core_c0)[0]'(by decide +kernel) = 0x00001137#32)
  | 1, _ => exact (by decide +kernel :
      (imemWordsOfImage ed25519_3core_c1)[0]'(by decide +kernel) = 0x00001137#32)
  | 2, _ => exact (by decide +kernel :
      (imemWordsOfImage ed25519_3core_c2)[0]'(by decide +kernel) = 0x00001137#32)

private theorem noQuantaRdAt_0000_ed3 (c : Fin 3) :
    NoQuantaRdAt (activeCoreId c) ed3ReadyBioInit.shared 0#32 := by
  have hIm := imemMatchesImage_of_target ed3ReadyBioInit.shared.imems
    ed3ReadyBioInit_ready.2.2.2.2.2.2 c
  have h0Len : 0 < (imemWordsOfImage (imgOfCore c)).length := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact (by decide +kernel : 0 < (imemWordsOfImage ed25519_3core_c0).length)
    | 1, _ => exact (by decide +kernel : 0 < (imemWordsOfImage ed25519_3core_c1).length)
    | 2, _ => exact (by decide +kernel : 0 < (imemWordsOfImage ed25519_3core_c2).length)
  have hw0 : bioReadWord32 (activeCoreId c) ed3ReadyBioInit.shared 0#32 = 0x00001137#32 := by
    unfold bioReadWord32 routeAddr
    have h0 : ((0#32 &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by decide
    dsimp only
    rw [h0]
    exact (hIm 0 h0Len).trans (ed3_word0_val c)
  have hw2 :
      bioReadWord32 (activeCoreId c) ed3ReadyBioInit.shared (0#32 + 2#32) = 0x00001137#32 := by
    have hEq : bioReadWord32 (activeCoreId c) ed3ReadyBioInit.shared (0#32 + 2#32) =
        bioReadWord32 (activeCoreId c) ed3ReadyBioInit.shared 0#32 := by
      unfold bioReadWord32 routeAddr
      rfl
    rw [hEq, hw0]
  unfold NoQuantaRdAt picoLatchedWord
  dsimp only
  rw [show (0#32 : BitVec 32).getLsbD 1 = false by decide, Bool.false_and]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold bioFetchWord32 bioReadHalf
  rw [hw0, hw2, picoDecodeAll_eq_direct]
  exact ⟨by decide, by decide⟩

private theorem feedEdBaseInputs_frame (rs : List (BitVec 32)) (bio0 : BioSystem)
    (hr : rs.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0) :
    (feedEdBaseInputs rs bio0).cores = bio0.cores ∧
    (feedEdBaseInputs rs bio0).coreEnabled = bio0.coreEnabled ∧
    (feedEdBaseInputs rs bio0).shared.imems = bio0.shared.imems := by
  have hCap : (bio0.shared.fifos.get 0).entries.length + rs.length ≤ bioFifoDepth := by
    rw [hR.2.2.2.1 0, hr]
    decide
  have hP := hostPushFifoWords_entries bio0 0 rs hCap
  exact ⟨hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩

private theorem ed3_core_indexed_exists (rs : List (BitVec 32)) (c : Fin 3) :
    ∃ InvAt : Nat → BioCoreState → Imem → Prop,
      rs.length = 8 →
      (∀ st im, ImemMatchesImage im (imgOfCore c) → st.trapped = false →
        st.pendingWb = none → st.pc = 0#32 → InvAt 0 st im) ∧
      (∀ k st im, k ≤ (ed3CoreTrace rs c).length → InvAt k st im →
        ImemMatchesImage im (imgOfCore c)) ∧
      (∀ st im, InvAt (ed3CoreTrace rs c).length st im →
        CoreEndState c st im ∧
        st.pc = match c.val with | 0 => 0x0736#32 | 1 => 0x06fa#32 | _ => 0x072a#32) ∧
      (∀ (k : Nat) (hk : k < (ed3CoreTrace rs c).length) st im sh,
        InvAt k st im → sh.imems.get (activeCoreId c) = im →
        st.pc = ((ed3CoreTrace rs c)[k]'hk).1 ∧ st.trapped = false ∧
        NoQuantumAccess (activeCoreId c) st sh ∧ NoGpioAccess (activeCoreId c) st sh ∧
        IoStepMatches (activeCoreId c) ((ed3CoreTrace rs c)[k]'hk).2 st sh (InvAt (k + 1))) := by
  by_cases hr : rs.length = 8
  · have hAll : CoreIoExec (activeCoreId c) (ed3CoreTrace rs c)
        (fun s m => coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧ s.pc = 0#32)
        (fun s m => CoreEndState c s m ∧
          s.pc = match c.val with | 0 => 0x0736#32 | 1 => 0x06fa#32 | _ => 0x072a#32) :=
      CoreIoExec.of_pointwise fun s m ⟨hld, hnt, hnp, hpc⟩ =>
        ed3_core_full_exec rs hr c s m hld hnt hnp hpc
    obtain ⟨InvAt, h0, hIm, hEnd, hStep⟩ := coreIoExec_to_indexed_imem hAll
    exact ⟨InvAt, fun _ =>
      ⟨fun st im him hnt hnp hpc =>
        h0 st im ⟨coreImemLoaded_of_imemMatchesImage c him, hnt, hnp, hpc⟩ him,
       hIm, hEnd, hStep⟩⟩
  · exact ⟨fun _ _ _ => False, fun h => absurd h hr⟩

private noncomputable def ed3CoreAt (rs : List (BitVec 32)) (c : Fin 3) :
    Nat → BioCoreState → Imem → Prop :=
  Classical.choose (ed3_core_indexed_exists rs c)

private theorem ed3_comm_done_out (rs : List (BitVec 32)) (p : Nat × Nat × Nat)
    (sh : BioSharedState) (hr : rs.length = 8)
    (hp0 : p.1 = (ed3CoreTrace rs 0).length)
    (hInv : ed3IoInv rs (ioProg (ed3CoreTrace rs) p) sh) :
    (sh.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rs ∧
    (edScalarmultBaseSpecWords rs).length = 8 ∧
    (sh.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hq0 : (ioProg (ed3CoreTrace rs) p).1 = (ioOfTrace (ed3CoreTrace rs 0)).length := by
    dsimp only [ioProg]
    rw [hp0, ioPos_length]
  exact ed3IoInv_done_out rs hr hInv hq0

private theorem ed3_wave_spec (rs : List (BitVec 32)) (hr : rs.length = 8) :
    SchedUnblocked (ed3CoreTrace rs) (fun p' sh => ed3IoInv rs (ioProg (ed3CoreTrace rs) p') sh)
      (expandIoSched (ed3CoreTrace rs) ed3IoSched) (0, 0, 0) ∧
    (∀ c : Fin 3,
      progGet (schedProgress (expandIoSched (ed3CoreTrace rs) ed3IoSched) (0, 0, 0)) c =
        (ed3CoreTrace rs c).length) ∧
    (expandIoSched (ed3CoreTrace rs) ed3IoSched).length ≤ ed3SchedBound := by
  have hExp := expandIoSched_spec (ed3CoreTrace rs) (ed3IoInv rs) ed3IoSched
    (ed3IoSched_unblocked rs hr) (ed3IoSched_end rs hr)
  refine ⟨hExp.1, hExp.2.1, ?_⟩
  rw [hExp.2.2]
  exact ed3CoreTrace_sum_len_le rs hr

private theorem ed3_reset_rel_aux (sh : BioSharedState) (c : Fin 3)
    (hnqr : NoQuantaRdAt (activeCoreId c) sh 0#32) :
    ∃ qc : PicoRv32State,
      CoreBoundaryRel (activeCoreId c) qc
        (BioCoreState.reset { regs := { ({} : BioRegs) with X2 := 0#32 } }) sh := by
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  have hRegs0 : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
    dsimp only [witnessQ0, preCore, absBioRegs,
      LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg, zeroQVec32]
    rfl
  obtain ⟨qc, _, hRel⟩ := qPicoRv32_reset_establishes_rel (activeCoreId c) witnessQ0 preCore
    sh {} witnessRstInp hRegs0 ⟨by decide, by decide⟩ rfl hnqr
  exact ⟨qc, hRel⟩

end InitHelpers

public section

/-- **Concrete Non-Vacuity Witness (`ed25519_3bio_init_exists`, ZERO Kraken TCB):**
Constructively proves that the preconditions of all `ed25519_3bio` theorems — including
`CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio)` and `CoreBoundaryRel` for fabricated
`1,202`-FF Quartz `qPicoRv32` across all 3 active cores — are simultaneously satisfiable. -/
theorem ed25519_3bio_init_exists :
    ∃ (bio0 : BioSystem) (q : Fin 3 → PicoRv32State),
      CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0 ∧
      ∀ c : Fin 3, CoreBoundaryRel (activeCoreId c) (q c)
        (bio0.cores.get (activeCoreId c)) bio0.shared := by
  have hCoreEx : ∀ c : Fin 3, ∃ qc : PicoRv32State,
      CoreBoundaryRel (activeCoreId c) qc
        (ed3ReadyBioInit.cores.get (activeCoreId c)) ed3ReadyBioInit.shared := fun c => by
    have hGet : ed3ReadyBioInit.cores.get (activeCoreId c) =
        BioCoreState.reset { regs := { ({} : BioRegs) with X2 := 0#32 } } := by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    rw [hGet]
    exact ed3_reset_rel_aux ed3ReadyBioInit.shared c (noQuantaRdAt_0000_ed3 c)
  exact ⟨ed3ReadyBioInit, fun c => Classical.choose (hCoreEx c), ed3ReadyBioInit_ready,
    fun c => Classical.choose_spec (hCoreEx c)⟩

/-! ## 3. Complete `Kahn3CoreSpecCt` & `Ed3BioSystemContract` (`ed25519_3bio`) -/

/-- Complete zero-Kraken-TCB `Kahn3CoreSpecCt` instantiating `ed25519_3core_c{0,1,2}`
(`mask = 7#4`). -/
noncomputable def ed25519_3bio_kahnSpec :
    Kahn3CoreSpecCt (List (BitVec 32)) (TargetImemsLoaded .ed25519_3bio)
      (fun r => r.length = 8) feedEdBaseInputs edScalarmultBaseSpecWords where
  coreImemOk c im := ImemMatchesImage im (imgOfCore c)
  imemPred_of_ok := targetImems_ed25519_3bio_of_ok
  feed_frame := feedEdBaseInputs_frame
  endPc c := match c.val with | 0 => 0x0736#32 | 1 => 0x06fa#32 | _ => 0x072a#32
  tr := ed3CoreTrace
  coreCycles := ed3PicoCycles
  constComm c := traceCommKind (ed3CoreTrace ed3RefScalar c)
  constCore2Pcs := (ed3CoreTrace ed3RefScalar 2).map Prod.fst
  constFilteredPcs c := ((ed3CoreTrace ed3RefScalar c).map Prod.fst).filter (!isAddSubCtPc c ·)
  constCycles c := ed3PicoCycles c ((ed3CoreTrace ed3RefScalar c).map Prod.fst)
  tr_comm rs c hr := (ed3CoreTrace_ct_all rs ed3RefScalar hr ed3RefScalar_length).1 c
  tr_core2_pcs rs hr := (ed3CoreTrace_ct_all rs ed3RefScalar hr ed3RefScalar_length).2.1
  tr_filtered_pcs rs c hr := (ed3CoreTrace_ct_all rs ed3RefScalar hr ed3RefScalar_length).2.2.1 c
  tr_cycles rs c hr := (ed3CoreTrace_ct_all rs ed3RefScalar hr ed3RefScalar_length).2.2.2.1 c
  coreAt := ed3CoreAt
  coreAt_init rs bio0 c hr hR := by
    have hSpec := Classical.choose_spec (ed3_core_indexed_exists rs c) hr
    have hf := feedEdBaseInputs_frame rs bio0 hr hR
    have hMask : (7#4).getLsbD (activeCoreId c).val = true := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact (by decide : (7#4).getLsbD 0 = true)
      | 1, _ => exact (by decide : (7#4).getLsbD 1 = true)
      | 2, _ => exact (by decide : (7#4).getLsbD 2 = true)
    have hCore0 := hR.2.1 (activeCoreId c) hMask
    have hImM := imemMatchesImage_of_target bio0.shared.imems hR.2.2.2.2.2.2 c
    rw [hf.1, hf.2.2]
    exact hSpec.1 _ _ hImM hCore0.2.1 hCore0.2.2.1 hCore0.1
  coreAt_imem rs c k st im hr hle hAt :=
    (Classical.choose_spec (ed3_core_indexed_exists rs c) hr).2.1 k st im hle hAt
  coreAt_step rs c k hk st im sh hr hAt hIm :=
    (Classical.choose_spec (ed3_core_indexed_exists rs c) hr).2.2.2 k hk st im sh hAt hIm
  coreAt_end rs c st im hr hAt :=
    (Classical.choose_spec (ed3_core_indexed_exists rs c) hr).2.2.1 st im hAt
  commInv rs p sh := ed3IoInv rs (ioProg (ed3CoreTrace rs) p) sh
  comm_eq rs p sh₁ sh₂ hEq hInv := by
    by_cases hr : rs.length = 8
    · exact ed3IoInv_eq rs hr _ sh₁ sh₂ hEq hInv
    · exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, sharedSliceMatch_eq hEq hInv.2.2.2⟩
  comm_init rs bio0 hr hR := by
    have hZ : ioProg (ed3CoreTrace rs) (0, 0, 0) = (0, 0, 0) := rfl
    rw [hZ]
    exact ed3IoInv_init rs hr hR
  comm_step rs p sh c hk hr hInv :=
    liftIoInv_comm_step (ed3CoreTrace rs) (ed3IoInv rs) (ed3IoInv_step rs hr)
      (ed3CoreTrace0_halt_last rs hr) p sh c hk hInv
  comm_done_out rs p sh hr _ hp0 hInv := ed3_comm_done_out rs p sh hr hp0 hInv
  waveSched rs := expandIoSched (ed3CoreTrace rs) ed3IoSched
  schedBound := ed3SchedBound
  wave_len_le rs hr := (ed3_wave_spec rs hr).2.2
  wave_unblocked rs hr := (ed3_wave_spec rs hr).1
  wave_reaches_all_end rs c hr := (ed3_wave_spec rs hr).2.1 c

/-- **Top-Level Zero-Kraken-TCB `Ed3BioSystemContract` for `ed25519_3bio`:**
Unconditionally certifies arbitrary-interleaving safety, IMEM preservation, zero pre-halt traps,
constructive `.coreStep`-only reachability to exact `edScalarmultBaseSpecWords rWords` in FIFO2
+ 1-word cycle count in FIFO3, and RTL-cycle-balanced constant time across all 3 active cores. -/
noncomputable def ed25519_3bio_contract : Ed3BioSystemContract :=
  mkKahn3CoreBioContractCt ed25519_3bio_kahnSpec

end

/-! ## 4. Parametric Generic Kahn Stepping, Progress & `CoreFair` Engine -/

section KahnGenericHelpers

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
  (spec : Kahn3CoreSpecCt Inp imemPred validInp feedInputs expectedOut)

private theorem progGet_inc_same_e2e (p : Nat × Nat × Nat) (c : Fin 3) :
    progGet (progInc p c) c = progGet p c + 1 := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => rfl

private theorem progGet_inc_ne_e2e (p : Nat × Nat × Nat) {c d : Fin 3} (h : c ≠ d) :
    progGet (progInc p c) d = progGet p d := by
  rcases c with ⟨a, ha⟩
  rcases d with ⟨b, hb⟩
  have hab : a ≠ b := fun heq => h (Fin.ext heq)
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact absurd rfl hab
  | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ => rfl

private theorem enabled_to_fin3_e2e {en : Vec4 Bool} (h : en = ⟨true, true, true, false⟩)
    {cid : CoreId} (hen : en.get cid = true) : ∃ c : Fin 3, activeCoreId c = cid := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact ⟨0, rfl⟩
  | 1, _ => exact ⟨1, rfl⟩
  | 2, _ => exact ⟨2, rfl⟩
  | 3, _ => rw [h] at hen; cases hen

private noncomputable def kahn3RemCt (inp : Inp) (p : Nat × Nat × Nat) : Nat :=
  ((spec.tr inp 0).length - p.1) +
  ((spec.tr inp 1).length - p.2.1) +
  ((spec.tr inp 2).length - p.2.2)

private theorem kahn3At_noQuantum_e2e {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (c : Fin 3) :
    NoQuantumAccess (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared := by
  have hle := h.2.2.2.1 c
  by_cases hlt : progGet p c < (spec.tr inp c).length
  · exact (spec.coreAt_step inp c (progGet p c) hlt _ _ bio.shared h.1 (h.2.2.2.2.2 c) rfl).2.2.1
  · have heq : progGet p c = (spec.tr inp c).length := by omega
    have hend := (spec.coreAt_end inp c _ _ h.1 (heq ▸ h.2.2.2.2.2 c)).1
    unfold CoreEndState at hend
    by_cases h0 : c.val = 0
    · simp only [h0, ↓reduceIte] at hend
      exact noQuantumAccess_of_trapped _ _ _ hend
    · simp only [h0, ↓reduceIte] at hend
      exact (hend.2 bio.shared rfl).1

private theorem kahn3At_viewEq_e2e {inp : Inp} {p : Nat × Nat × Nat} {bio₁ bio₂ : BioSystem}
    (hv : BioCryptoViewEq bio₁ bio₂) (h : Kahn3AtCt spec inp p bio₁) :
    Kahn3AtCt spec inp p bio₂ :=
  ⟨h.1, hv.2.1 ▸ h.2.1, hv.1 ▸ h.2.2.1, h.2.2.2.1,
   spec.comm_eq inp p bio₁.shared bio₂.shared hv.2.2.2 h.2.2.2.2.1,
   fun c => by
     have hc := h.2.2.2.2.2 c
     rw [hv.1, hv.2.2.1] at hc
     exact hc⟩

private theorem kahn3At_unblocked_stepCore_e2e {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (c : Fin 3) (env : BioCoreEnv)
    (hk : progGet p c < (spec.tr inp c).length)
    (hUnb : IoOpUnblocked ((spec.tr inp c)[progGet p c]'hk).2 bio.shared) :
    let (st', sh', _) := stepCore (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared env
    Kahn3AtCt spec inp (progInc p c)
      { bio with cores := bio.cores.set (activeCoreId c) st', shared := sh' } := by
  have hStep := spec.coreAt_step inp c (progGet p c) hk _ _ bio.shared h.1 (h.2.2.2.2.2 c) rfl
  have hComm := spec.comm_step inp p bio.shared c hk h.1 h.2.2.2.2.1
  have hle' : ∀ d : Fin 3, progGet (progInc p c) d ≤ (spec.tr inp d).length := fun d => by
    by_cases hdc : c = d
    · subst hdc; rw [progGet_inc_same_e2e]; omega
    · rw [progGet_inc_ne_e2e p hdc]; exact h.2.2.2.1 d
  have hc3ne : activeCoreId c ≠ (3 : CoreId) := fun heq => by
    have := congrArg (Fin.val : CoreId → Nat) heq
    simp [activeCoreId] at this
    omega
  have hc3t : ∀ st', ((bio.cores.set (activeCoreId c) st').get 3).trapped = false := fun st' => by
    rw [Vec4.get_set_of_ne _ hc3ne]
    exact h.2.2.1
  have hother : ∀ (st' : BioCoreState) (sh' : BioSharedState), (∀ d : Fin 3, d ≠ c →
      sh'.imems.get (activeCoreId d) = bio.shared.imems.get (activeCoreId d)) →
      spec.coreAt inp c (progGet p c + 1) st' (sh'.imems.get (activeCoreId c)) →
      ∀ d : Fin 3, spec.coreAt inp d (progGet (progInc p c) d)
        ((bio.cores.set (activeCoreId c) st').get (activeCoreId d))
        (sh'.imems.get (activeCoreId d)) := fun st' sh' himO hAtC d => by
    by_cases hdc : d = c
    · subst hdc; rw [progGet_inc_same_e2e, Vec4.get_set_same]; exact hAtC
    · have hne : activeCoreId c ≠ activeCoreId d := fun heq =>
        hdc (Fin.ext (show d.val = c.val from (congrArg (Fin.val : CoreId → Nat) heq).symm))
      rw [progGet_inc_ne_e2e p (Ne.symm hdc), Vec4.get_set_of_ne _ hne, himO d hdc]
      exact h.2.2.2.2.2 d
  have hio := hStep.2.2.2.2
  dsimp only [IoOpUnblocked] at hUnb
  dsimp only at hComm
  cases hop : ((spec.tr inp c)[progGet p c]'hk).2 with
  | pure =>
    rw [hop] at hio hComm
    obtain ⟨st', im', hst, _, hm'⟩ := hio env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle',
      spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hComm,
      hother st' _ (fun d hne => Vec4.get_set_of_ne bio.shared.imems (fun heq =>
        hne (Fin.ext (show d.val = c.val from (congrArg (Fin.val : CoreId → Nat) heq).symm))) im')
        (by simpa [Vec4.get_set_same] using hm')⟩
  | readClk =>
    rw [hop] at hio hComm
    obtain ⟨st', hst, hm'⟩ := hio env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle', hComm, hother st' bio.shared (fun _ _ => rfl) hm'⟩
  | fifoPush fid val =>
    rw [hop] at hio hComm hUnb
    obtain ⟨st', hst, hm'⟩ := hio.2 hUnb env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle', hComm hUnb, hother st' _ (fun _ _ => rfl) hm'⟩
  | fifoPushAny fid =>
    rw [hop] at hio hComm hUnb
    obtain ⟨st', val, hst, hm'⟩ := hio.2 hUnb env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle', hComm hUnb val, hother st' _ (fun _ _ => rfl) hm'⟩
  | fifoPop fid val =>
    rw [hop] at hio hComm hUnb
    obtain ⟨⟨rest, hent⟩, hcm'⟩ := hComm hUnb
    obtain ⟨st', hst, hm'⟩ := hio.2 rest hent env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle', hcm', hother st' _ (fun _ _ => rfl) hm'⟩
  | evSet mask =>
    rw [hop] at hio hComm
    obtain ⟨st', hst, hm'⟩ := hio env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle', hComm, hother st' _ (fun _ _ => rfl) hm'⟩
  | evClr mask =>
    rw [hop] at hio hComm
    obtain ⟨st', hst, hm'⟩ := hio env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle', hComm, hother st' _ (fun _ _ => rfl) hm'⟩
  | evWait mask =>
    rw [hop] at hio hComm hUnb
    obtain ⟨st', hst, hm'⟩ := hio.2 hUnb env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t st', hle', hComm hUnb, hother st' _ (fun _ _ => rfl) hm'⟩
  | halt =>
    rw [hop] at hio hComm
    obtain ⟨hst, hm'⟩ := hio env
    rw [hst]
    exact ⟨h.1, h.2.1, hc3t _, hle', hComm.2.2, hother _ bio.shared (fun _ _ => rfl) hm'⟩

private theorem kahn3At_unblocked_step_e2e {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (c : Fin 3) (clk : BitVec 30)
    (hk : progGet p c < (spec.tr inp c).length)
    (hUnb : IoOpUnblocked ((spec.tr inp c)[progGet p c]'hk).2 bio.shared) :
    Kahn3AtCt spec inp (progInc p c) (stepSystem bio (.coreStep (activeCoreId c) clk)).1 := by
  have hen : bio.coreEnabled.get (activeCoreId c) = true := by
    rw [h.2.1]
    rcases c with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ => rfl
  have hsc := kahn3At_unblocked_stepCore_e2e spec h c { clkCount := clk } hk hUnb
  simp only [stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hsc

private theorem kahn3RemCt_inc_lt (inp : Inp) (p : Nat × Nat × Nat) (c : Fin 3)
    (hk : progGet p c < (spec.tr inp c).length) :
    kahn3RemCt spec inp (progInc p c) < kahn3RemCt spec inp p := by
  unfold kahn3RemCt
  rcases p with ⟨p0, p1, p2⟩
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change p0 < (spec.tr inp 0).length at hk
    simp only [progInc]
    omega
  | 1, _ =>
    change p1 < (spec.tr inp 1).length at hk
    simp only [progInc]
    omega
  | 2, _ =>
    change p2 < (spec.tr inp 2).length at hk
    simp only [progInc]
    omega

private theorem kahn3At_step_strict_or_same {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (ev : BioEvent) (hEv : IsCryptoEnvBioEvent ev) :
    (Kahn3AtCt spec inp p (stepSystem bio ev).1 ∧ BioCryptoViewEq bio (stepSystem bio ev).1) ∨
    (∃ (c : Fin 3), progGet p c < (spec.tr inp c).length ∧
      Kahn3AtCt spec inp (progInc p c) (stepSystem bio ev).1 ∧
      kahn3RemCt spec inp (progInc p c) < kahn3RemCt spec inp p) := by
  cases ev with
  | coreStep cid clk =>
    by_cases hen : bio.coreEnabled.get cid = true
    · obtain ⟨c, hc⟩ := enabled_to_fin3_e2e h.2.1 hen
      subst hc
      have hle := h.2.2.2.1 c
      by_cases hk : progGet p c < (spec.tr inp c).length
      · have hStep := spec.coreAt_step inp c (progGet p c) hk _ _ bio.shared h.1
          (h.2.2.2.2.2 c) rfl
        have hio := hStep.2.2.2.2
        have hRemLt := kahn3RemCt_inc_lt spec inp p c hk
        cases hop : ((spec.tr inp c)[progGet p c]'hk).2 with
        | fifoPush fid val =>
          rw [hop] at hio
          cases hw : (bio.shared.fifos.get fid).writable with
          | false =>
            have hblk := hio.1 hw { clkCount := clk }
            have heq := stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])
            exact .inl ⟨heq.symm ▸ h, heq.symm ▸ BioCryptoViewEq.refl bio⟩
          | true =>
            exact .inr ⟨c, hk, kahn3At_unblocked_step_e2e spec h c clk hk (hop ▸ hw), hRemLt⟩
        | fifoPushAny fid =>
          rw [hop] at hio
          cases hw : (bio.shared.fifos.get fid).writable with
          | false =>
            have hblk := hio.1 hw { clkCount := clk }
            have heq := stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])
            exact .inl ⟨heq.symm ▸ h, heq.symm ▸ BioCryptoViewEq.refl bio⟩
          | true =>
            exact .inr ⟨c, hk, kahn3At_unblocked_step_e2e spec h c clk hk (hop ▸ hw), hRemLt⟩
        | fifoPop fid val =>
          rw [hop] at hio
          cases hrd : (bio.shared.fifos.get fid).readable with
          | false =>
            have hblk := hio.1 hrd { clkCount := clk }
            have heq := stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])
            exact .inl ⟨heq.symm ▸ h, heq.symm ▸ BioCryptoViewEq.refl bio⟩
          | true =>
            exact .inr ⟨c, hk, kahn3At_unblocked_step_e2e spec h c clk hk (hop ▸ hrd), hRemLt⟩
        | evWait mask =>
          rw [hop] at hio
          by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
          · have hblk := hio.1 hz { clkCount := clk }
            have heq := stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])
            exact .inl ⟨heq.symm ▸ h, heq.symm ▸ BioCryptoViewEq.refl bio⟩
          · exact .inr ⟨c, hk, kahn3At_unblocked_step_e2e spec h c clk hk (hop ▸ hz), hRemLt⟩
        | pure | readClk | evSet _ | evClr _ | halt =>
          exact .inr ⟨c, hk, kahn3At_unblocked_step_e2e spec h c clk hk (by rw [hop]; trivial),
            hRemLt⟩
      · have heq : progGet p c = (spec.tr inp c).length := by omega
        have hend := (spec.coreAt_end inp c _ _ h.1 (heq ▸ h.2.2.2.2.2 c)).1
        unfold CoreEndState at hend
        by_cases h0 : c.val = 0
        · simp only [h0, ↓reduceIte] at hend
          have heqSys := stepSystem_coreStep_trapped_eq bio (activeCoreId c) clk hend
          exact .inl ⟨heqSys.symm ▸ h, heqSys.symm ▸ BioCryptoViewEq.refl bio⟩
        · simp only [h0, ↓reduceIte] at hend
          have hnoop := (hend.2 bio.shared rfl).2.2 { clkCount := clk }
          have heqSys : (stepSystem bio (.coreStep (activeCoreId c) clk)).1 = bio := by
            simp [stepSystem, hen, hnoop, vec4_set_get_same]
          exact .inl ⟨heqSys.symm ▸ h, heqSys.symm ▸ BioCryptoViewEq.refl bio⟩
    · have heqSys : (stepSystem bio (.coreStep cid clk)).1 = bio := by
        simp [stepSystem, Bool.eq_false_iff.mpr hen]
      exact .inl ⟨heqSys.symm ▸ h, heqSys.symm ▸ BioCryptoViewEq.refl bio⟩
  | quantumTick qf clk =>
    have hv := stepSystem_quantumTick_viewEq bio qf clk fun cid hen =>
      let ⟨c, hc⟩ := enabled_to_fin3_e2e h.2.1 hen
      hc ▸ kahn3At_noQuantum_e2e spec h c
    exact .inl ⟨kahn3At_viewEq_e2e spec hv h, hv⟩
  | pinChange pins =>
    have hv := stepSystem_pinChange_viewEq bio pins
    exact .inl ⟨kahn3At_viewEq_e2e spec hv h, hv⟩
  | dmaReqSet _ | host _ => cases hEv

private theorem ioOpUnblocked_of_viewEq {bio₁ bio₂ : BioSystem}
    (hv : BioCryptoViewEq bio₁ bio₂) (op : BioIoOp) (h : IoOpUnblocked op bio₁.shared) :
    IoOpUnblocked op bio₂.shared := by
  have hsh := hv.2.2.2
  cases op with
  | pure | readClk | evSet _ | evClr _ | halt => trivial
  | fifoPush fid _ | fifoPushAny fid =>
    simpa [IoOpUnblocked, hsh.1] using h
  | fifoPop fid _ =>
    simpa [IoOpUnblocked, hsh.1] using h
  | evWait mask =>
    have hAgg : bio₂.shared.aggregatedEvents = bio₁.shared.aggregatedEvents := by
      simp [BioSharedState.aggregatedEvents, hsh.1, hsh.2.1, hsh.2.2.1]
    simpa [IoOpUnblocked, hAgg] using h

private theorem kahn3At_init_e2e {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0) :
    Kahn3AtCt spec inp (0, 0, 0) (feedInputs inp bio0) := by
  have hf := spec.feed_frame inp bio0 hI hR
  have hEn : (feedInputs inp bio0).coreEnabled = ⟨true, true, true, false⟩ := by
    rw [hf.2.1]
    rcases hbe : bio0.coreEnabled with ⟨e0, e1, e2, e3⟩
    have h0 : e0 = true := by have := hR.1 0; rw [hbe] at this; exact this
    have h1 : e1 = true := by have := hR.1 1; rw [hbe] at this; exact this
    have h2 : e2 = true := by have := hR.1 2; rw [hbe] at this; exact this
    have h3 : e3 = false := by have := hR.1 3; rw [hbe] at this; exact this
    rw [h0, h1, h2, h3]
  refine ⟨hI, hEn, by rw [hf.1]; exact hR.2.2.1 3 rfl, fun c => by
      rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => exact Nat.zero_le _,
    spec.comm_init inp bio0 hI hR, fun c => ?_⟩
  have h0 : progGet (0, 0, 0) c = 0 := by
    rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => rfl
  rw [h0]
  exact spec.coreAt_init inp bio0 c hI hR

private theorem runTrace_unblocked_coreStep {inp : Inp} :
    ∀ (sched : List (Fin 3)) (p : Nat × Nat × Nat) (bio : BioSystem),
      Kahn3AtCt spec inp p bio →
      SchedUnblocked (spec.tr inp) (spec.commInv inp) sched p →
      Kahn3AtCt spec inp (schedProgress sched p)
        (runTrace bio (sched.map fun c => .coreStep (activeCoreId c) 0#30))
  | [], _, _, h, _ => h
  | c :: rest, p, bio, h, ⟨hk, hGuard, hRest⟩ => by
    have hUnb : IoOpUnblocked ((spec.tr inp c)[progGet p c]'hk).2 bio.shared := by
      have hg := hGuard bio.shared h.2.2.2.2.1
      cases hop : ((spec.tr inp c)[progGet p c]'hk).2 <;>
        (rw [hop] at hg; exact hg)
    have hAdv := kahn3At_unblocked_step_e2e spec h c 0#30 hk hUnb
    have hProg : schedProgress (c :: rest) p = schedProgress rest (progInc p c) := by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    rw [hProg]
    exact runTrace_unblocked_coreStep rest (progInc p c) _ hAdv hRest

private theorem kahn3At_stepCore_preserves {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3AtCt spec inp p bio) (c : Fin 3) (env : BioCoreEnv) :
    let (st', sh', _) := stepCore (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared env
    ∃ p', Kahn3AtCt spec inp p'
      { bio with cores := bio.cores.set (activeCoreId c) st', shared := sh' } := by
  have hle := h.2.2.2.1 c
  by_cases hk : progGet p c < (spec.tr inp c).length
  · have hStep := spec.coreAt_step inp c (progGet p c) hk _ _ bio.shared h.1 (h.2.2.2.2.2 c) rfl
    have hio := hStep.2.2.2.2
    cases hop : ((spec.tr inp c)[progGet p c]'hk).2 with
    | fifoPush fid val =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        rw [hio.1 hw env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      | true => exact ⟨progInc p c, kahn3At_unblocked_stepCore_e2e spec h c env hk (hop ▸ hw)⟩
    | fifoPushAny fid =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        rw [hio.1 hw env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      | true => exact ⟨progInc p c, kahn3At_unblocked_stepCore_e2e spec h c env hk (hop ▸ hw)⟩
    | fifoPop fid val =>
      rw [hop] at hio
      cases hrd : (bio.shared.fifos.get fid).readable with
      | false =>
        rw [hio.1 hrd env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      | true => exact ⟨progInc p c, kahn3At_unblocked_stepCore_e2e spec h c env hk (hop ▸ hrd)⟩
    | evWait mask =>
      rw [hop] at hio
      by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
      · rw [hio.1 hz env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      · exact ⟨progInc p c, kahn3At_unblocked_stepCore_e2e spec h c env hk (hop ▸ hz)⟩
    | pure | readClk | evSet _ | evClr _ | halt =>
      exact ⟨progInc p c, kahn3At_unblocked_stepCore_e2e spec h c env hk (by rw [hop]; trivial)⟩
  · have heq : progGet p c = (spec.tr inp c).length := by omega
    have hend := (spec.coreAt_end inp c _ _ h.1 (heq ▸ h.2.2.2.2.2 c)).1
    unfold CoreEndState at hend
    by_cases h0 : c.val = 0
    · simp only [h0, ↓reduceIte] at hend
      have hblk : stepCore (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared env =
          (bio.cores.get (activeCoreId c), bio.shared, .blocked .trapped) := by
        unfold stepCore
        simp [hend]
      rw [hblk]
      exact ⟨p, by simpa [vec4_set_get_same] using h⟩
    · simp only [h0, ↓reduceIte] at hend
      rw [(hend.2 bio.shared rfl).2.2 env]
      exact ⟨p, by simpa [vec4_set_get_same] using h⟩

private theorem kahn3Inv_of_bioSystemSteps {inp : Inp} {bio0 bio : BioSystem}
    {evs : List BioEvent} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedInputs inp bio0) bio) :
    ∃ p, Kahn3AtCt spec inp p bio := by
  have hAux : ∀ {s1 s2 : BioSystem} {es : List BioEvent},
      BioSystemSteps es s1 s2 → (∀ ev ∈ es, IsCryptoEnvBioEvent ev) →
      (∃ p, Kahn3AtCt spec inp p s1) →
      ∃ p, Kahn3AtCt spec inp p s2 := by
    intro s1 s2 es hst
    induction hst with
    | nil _ => exact fun _ h1 => h1
    | @cons ev rest sA sB sC h1 _ ih =>
      intro hev ⟨p, hp⟩
      have hEv0 := hev ev (List.mem_cons_self ..)
      have hEvR : ∀ e ∈ rest, IsCryptoEnvBioEvent e := fun e hm =>
        hev e (List.mem_cons_of_mem _ hm)
      have hB : ∃ p', Kahn3AtCt spec inp p' sB := by
        rw [← h1]
        rcases kahn3At_step_strict_or_same spec hp ev hEv0 with ⟨ha, _⟩ | ⟨c, _, hb, _⟩
        · exact ⟨p, ha⟩
        · exact ⟨progInc p c, hb⟩
      exact ih hEvR hB
  exact hAux hSteps hEv ⟨(0, 0, 0), kahn3At_init_e2e spec hI hR⟩

include spec in
private theorem kahn3CoreCt_end_to_end_aux {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedInputs inp bio0) bioDone ∧
      imemPred bioDone.shared.imems ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  let evs := (spec.waveSched inp).map fun c => BioEvent.coreStep (activeCoreId c) 0#30
  have hCore : ∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk := by
    intro ev hev
    rcases List.mem_map.mp hev with ⟨c, _, rfl⟩
    exact ⟨activeCoreId c, 0#30, rfl⟩
  have hAtEnd := runTrace_unblocked_coreStep spec (spec.waveSched inp) (0, 0, 0)
    (feedInputs inp bio0) (kahn3At_init_e2e spec hI hR) (spec.wave_unblocked inp hI)
  have hp0 : progGet (schedProgress (spec.waveSched inp) (0, 0, 0)) 0 = (spec.tr inp 0).length :=
    spec.wave_reaches_all_end inp 0 hI
  have hDone : Core3Done (runTrace (feedInputs inp bio0) evs) :=
    (spec.coreAt_end inp 0 _ _ hAtEnd.1 (hp0 ▸ hAtEnd.2.2.2.2.2 0)).1
  have hIm : imemPred (runTrace (feedInputs inp bio0) evs).shared.imems :=
    spec.imemPred_of_ok _ fun c =>
      spec.coreAt_imem inp c _ _ _ hAtEnd.1 (hAtEnd.2.2.2.1 c) (hAtEnd.2.2.2.2.2 c)
  obtain ⟨hF2, _, hF3⟩ := spec.comm_done_out inp _ _ hAtEnd.1 hAtEnd.2.2.2.1 hp0 hAtEnd.2.2.2.2.1
  exact ⟨evs, runTrace (feedInputs inp bio0) evs, hCore, bioSystemSteps_of_runTrace _ _,
    hIm, hDone, hF2, hF3⟩

include spec in
private theorem kahn3CoreCt_trace_safe_aux {inp : Inp} {bio0 bio' : BioSystem} {evs : List BioEvent}
    (hI : validInp inp) (hR : CryptoBioReadyState 7#4 imemPred bio0)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedInputs inp bio0) bio') :
    imemPred bio'.shared.imems ∧
    (¬ (bio'.cores.get 0).trapped = true → ∀ cid : CoreId, (bio'.cores.get cid).trapped = false) ∧
    ((bio'.cores.get 0).trapped = true →
      (hostPopFifoWords bio' ⟨2, by decide⟩ 8).1 = expectedOut inp ∧
      (bio'.shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  obtain ⟨p, hp⟩ := kahn3Inv_of_bioSystemSteps spec hI hR hEvs hSteps
  refine ⟨spec.imemPred_of_ok _ fun c =>
      spec.coreAt_imem inp c _ _ _ hp.1 (hp.2.2.2.1 c) (hp.2.2.2.2.2 c),
    fun hNotDone cid => ?_, fun hDone => ?_⟩
  · by_cases h3 : cid.val < 3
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
            have := hp.2.2.2.1 c; omega
          have hend := (spec.coreAt_end inp c _ _ hp.1 (heq ▸ hp.2.2.2.2.2 c)).1
          simp only [CoreEndState, h0, ↓reduceIte] at hend
          exact hend.1
    · have hcid3 : cid = 3 := Fin.ext (by omega)
      rw [hcid3]
      exact hp.2.2.1
  · have hp0 : p.1 = (spec.tr inp 0).length := by
      have hle := hp.2.2.2.1 0
      by_cases hlt : p.1 < (spec.tr inp 0).length
      · have hnt := (spec.coreAt_step inp 0 _ hlt _ _ _ hp.1 (hp.2.2.2.2.2 0) rfl).2.1
        change (bio'.cores.get 0).trapped = false at hnt
        rw [hDone] at hnt
        cases hnt
      · change p.1 ≤ (spec.tr inp 0).length at hle
        omega
    obtain ⟨hF2, hLen, hF3⟩ := spec.comm_done_out inp p _ hp.1 hp.2.2.2.1 hp0 hp.2.2.2.2.1
    have hPop := hostPopFifoWords_exact bio' ⟨2, by decide⟩ (expectedOut inp) hF2
    rw [hLen] at hPop
    exact ⟨hPop.1, hF3⟩

private theorem kahn3CoreCt_fair_of_progress {inp : Inp} {bio0 : BioSystem}
    (hI : validInp inp) (hR : CryptoBioReadyState 7#4 imemPred bio0)
    (hProg : ∀ p bio, Kahn3AtCt spec inp p bio → p.1 < (spec.tr inp 0).length →
      ∃ (c : Fin 3) (hk : progGet p c < (spec.tr inp c).length),
        IoOpUnblocked ((spec.tr inp c)[progGet p c]'hk).2 bio.shared)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 7#4) :
    LeadsTo (fun _ => True)
      (fun i => Core3Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hInvAll : ∀ i, ∃ p, Kahn3AtCt spec inp p (tr i) := by
    intro i
    induction i with
    | zero => exact ⟨(0, 0, 0), h0 ▸ kahn3At_init_e2e spec hI hR⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      rw [hStep m]
      rcases kahn3At_step_strict_or_same spec hp (evs m) (hEv m) with ⟨h1, _⟩ | ⟨c, _, h2, _⟩
      · exact ⟨p, h1⟩
      · exact ⟨progInc p c, h2⟩
  have hMain : ∀ n i p, Kahn3AtCt spec inp p (tr i) →
      kahn3RemCt spec inp p = n →
      ∃ j, i ≤ j ∧ Core3Done (tr j) ∧
        ((tr j).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr j).shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i p hAt hrem
      by_cases hdone : p.1 = (spec.tr inp 0).length
      · have hdone' : progGet p 0 = (spec.tr inp 0).length := hdone
        have hend := (spec.coreAt_end inp 0 _ _ hAt.1 (hdone' ▸ hAt.2.2.2.2.2 0)).1
        have hout := spec.comm_done_out inp p (tr i).shared hAt.1 hAt.2.2.2.1 hdone hAt.2.2.2.2.1
        have h0 : activeCoreId 0 = (0 : CoreId) := rfl
        exact ⟨i, Nat.le_refl i, by simpa [Core3Done, CoreEndState, h0] using hend, hout.1,
          hout.2.2⟩
      · have hlt0 : p.1 < (spec.tr inp 0).length := by
          have := hAt.2.2.2.1 0
          change p.1 ≤ (spec.tr inp 0).length at this
          omega
        have hAdv : ∃ (j : Nat) (p' : Nat × Nat × Nat), i ≤ j ∧
            Kahn3AtCt spec inp p' (tr (j + 1)) ∧
            kahn3RemCt spec inp p' < kahn3RemCt spec inp p := by
          apply Classical.byContradiction
          intro hNoAdv
          have hStuck : ∀ d, Kahn3AtCt spec inp p (tr (i + d)) ∧
              BioCryptoViewEq (tr i) (tr (i + d)) := by
            intro d
            induction d with
            | zero => exact ⟨hAt, BioCryptoViewEq.refl _⟩
            | succ d' ihd =>
              have hst := kahn3At_step_strict_or_same spec ihd.1 (evs (i + d')) (hEv (i + d'))
              rw [show i + (d' + 1) = (i + d') + 1 by omega, hStep (i + d')]
              rcases hst with ⟨hs, hv⟩ | ⟨c, _, h2, hlt⟩
              · exact ⟨hs, ihd.2.trans hv⟩
              · exact absurd ⟨i + d', progInc p c, by omega,
                  by rwa [hStep (i + d')], hlt⟩ hNoAdv
          obtain ⟨c, hkp, hunbI⟩ := hProg p (tr i) hAt hlt0
          have hMask : (7#4).getLsbD (activeCoreId c).val = true := by
            rcases c with ⟨cv, hcv⟩
            match cv, hcv with
            | 0, _ => exact (by decide : (7#4).getLsbD 0 = true)
            | 1, _ => exact (by decide : (7#4).getLsbD 1 = true)
            | 2, _ => exact (by decide : (7#4).getLsbD 2 = true)
          obtain ⟨j, hij, clk, hevj⟩ := hFair (activeCoreId c) hMask i
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
          obtain ⟨hAtJ, hvJ⟩ := hStuck d
          have hunbJ := ioOpUnblocked_of_viewEq hvJ ((spec.tr inp c)[progGet p c]'hkp).2 hunbI
          have hNext := kahn3At_unblocked_step_e2e spec hAtJ c clk hkp hunbJ
          have hremLt := kahn3RemCt_inc_lt spec inp p c hkp
          exact hNoAdv ⟨i + d, progInc p c, by omega,
            by rw [hStep (i + d), hevj]; exact hNext, hremLt⟩
        obtain ⟨j, p', hij, hAt', hlt⟩ := hAdv
        obtain ⟨j', hjj', hRes⟩ := ih (kahn3RemCt spec inp p') (hrem ▸ hlt) (j + 1) p' hAt' rfl
        exact ⟨j', by omega, hRes⟩
  intro i _
  obtain ⟨p, hp⟩ := hInvAll i
  exact hMain (kahn3RemCt spec inp p) i p hp rfl

end KahnGenericHelpers

public section

/-! ## 5. Constructive `.coreStep`-Only End-to-End Correctness & Safety (`Safely`) -/

/-- **Zero-Hypothesis 3-Core End-to-End `BioSystemSteps` Theorem (`ed25519_3bio`, word API):**
For ANY 8-word scalar `rWords` and ANY clean ready 3-core `BioSystem`, there exists an explicit
`.coreStep`-only schedule `evs` (ZERO `.host _` events, ZERO SafeGCD hypotheses) executing
`ed25519_3core_c{0,1,2}` to Core 0 halt with IMEMs preserved,
`FIFO2 = edScalarmultBaseSpecWords rWords`, and 1-word cycle count in `FIFO3`. -/
theorem ed25519_3bio_end_to_end {rWords : List (BitVec 32)} {bio0 : BioSystem}
    (hr : rWords.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedEdBaseInputs rWords bio0) bioDone ∧
      TargetImemsLoaded .ed25519_3bio bioDone.shared.imems ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 :=
  kahn3CoreCt_end_to_end_aux ed25519_3bio_kahnSpec hr hReady

/-- **Zero-Hypothesis 3-Core End-to-End `BioSystemSteps` Theorem (`ed25519_3bio`, 32-byte API):**
Refines pure RFC 8032 `Ed25519.edScalarmultBaseSpec r` for ANY 32-byte scalar `r`. -/
theorem ed25519_3bio_end_to_end_bytes {r : List UInt8} {bio0 : BioSystem}
    (hr : r.length = 32)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0) :
    let rW := VexPerspective.bytesToWords32 r
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedEdBaseInputs rW bio0) bioDone ∧
      TargetImemsLoaded .ed25519_3bio bioDone.shared.imems ∧
      (bioDone.cores.get 0).trapped = true ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
        VexPerspective.bytesToWords32 (Ed25519.edScalarmultBaseSpec r) ∧
      VexPerspective.words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
        Ed25519.edScalarmultBaseSpec r ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  dsimp only
  have hrW : (VexPerspective.bytesToWords32 r).length = 8 := by
    rw [VexPerspective.bytesToWords32_length, hr]
  obtain ⟨evs, bioDone, hCore, hSteps, hIm, hTr, hF2, hF3⟩ :=
    ed25519_3bio_end_to_end hrW hReady
  have hF2' : (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
      VexPerspective.bytesToWords32 (Ed25519.edScalarmultBaseSpec r) := by
    rw [hF2, edScalarmultBaseSpecWords, words32ToBytes_bytesToWords32 r (by omega)]
  have hBytes : VexPerspective.words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
      Ed25519.edScalarmultBaseSpec r := by
    rw [hF2', words32ToBytes_bytesToWords32 _ (by rw [edScalarmultBaseSpec_length])]
  exact ⟨evs, bioDone, hCore, hSteps, hIm, hTr, hF2', hBytes, hF3⟩

/-- **Arbitrary-Interleaving Trace Safety (`ed25519_3bio_trace_safe`):**
Along ANY `BioSystemSteps` trace of `IsCryptoEnvBioEvent`s from `feedEdBaseInputs`, IMEMs remain
intact, no core traps before Core 0 halts, and once halted popping 8 words from `FIFO2` returns
exact `edScalarmultBaseSpecWords rWords` with 1-word cycle count in `FIFO3`. -/
theorem ed25519_3bio_trace_safe {rWords : List (BitVec 32)} {bio0 bio' : BioSystem}
    {evs : List BioEvent} (hr : rWords.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedEdBaseInputs rWords bio0) bio') :
    TargetImemsLoaded .ed25519_3bio bio'.shared.imems ∧
    (¬ (bio'.cores.get 0).trapped = true → ∀ cid : CoreId, (bio'.cores.get cid).trapped = false) ∧
    ((bio'.cores.get 0).trapped = true →
      (hostPopFifoWords bio' ⟨2, by decide⟩ 8).1 = edScalarmultBaseSpecWords rWords ∧
      (bio'.shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  kahn3CoreCt_trace_safe_aux ed25519_3bio_kahnSpec hr hReady hEvs hSteps

/-- **`Safely` Safety Theorem for 3-Core Ed25519 (`ed25519_3bio_safely`):**
Arbitrary interleavings of `IsCryptoEnvBioEvent` transitions preserve the 3-core Kahn invariant
and guarantee exact `FIFO2 = edScalarmultBaseSpecWords rWords` and `FIFO3.length = 1` upon halt. -/
theorem ed25519_3bio_safely {rWords : List (BitVec 32)} {bio0 : BioSystem}
    (hr : rWords.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => Core3Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedEdBaseInputs rWords bio0) :=
  kahn3CoreCt_safely ed25519_3bio_kahnSpec hr hReady

/-! ## 6. Universal Deadlock-Freedom (`kahn_progress`) & Per-Core `CoreFair` Liveness -/

/-- **Universal Arbitrary-Interleaving Deadlock-Freedom (`ed25519_3bio_kahn_progress`):**
At ANY reachable `Kahn3AtCt` state `(p, bio)` where Core 0 has not yet completed its trace,
at least one active core `c : Fin 3` has its next instruction-level step unblocked in `bio.shared`.
Directly lifts the kernel-verified `ed3WaitEcPinned_cert` / `ed3IoInv_progress` certificate. -/
theorem ed25519_3bio_kahn_progress {rWords : List (BitVec 32)} {p : Nat × Nat × Nat}
    {bio : BioSystem}
    (hAt : Kahn3AtCt ed25519_3bio_kahnSpec rWords p bio)
    (hlt0 : p.1 < (ed3CoreTrace rWords 0).length) :
    ∃ (c : Fin 3) (hk : progGet p c < (ed3CoreTrace rWords c).length),
      IoOpUnblocked ((ed3CoreTrace rWords c)[progGet p c]'hk).2 bio.shared := by
  by_cases hPure : ∃ (c : Fin 3) (hk : progGet p c < (ed3CoreTrace rWords c).length),
      isCommOp ((ed3CoreTrace rWords c)[progGet p c]'hk).2 = false
  · rcases hPure with ⟨c, hk, hnc⟩
    refine ⟨c, hk, ?_⟩
    cases hop : ((ed3CoreTrace rWords c)[progGet p c]'hk).2 <;>
      simp [isCommOp, hop] at hnc <;> trivial
  · have hAllComm : ∀ (c : Fin 3) (hk : progGet p c < (ed3CoreTrace rWords c).length),
        isCommOp ((ed3CoreTrace rWords c)[progGet p c]'hk).2 = true := fun c hk => by
      cases hc : isCommOp ((ed3CoreTrace rWords c)[progGet p c]'hk).2
      · exact absurd ⟨c, hk, hc⟩ hPure
      · rfl
    have hComm0 := hAllComm 0 hlt0
    have hq0 : progGet (ioProg (ed3CoreTrace rWords) p) 0 <
        (ioOfTrace (ed3CoreTrace rWords 0)).length := by
      rw [progGet_ioProg]
      exact (ioPos_step_of_true (ed3CoreTrace rWords 0) p.1 hlt0 hComm0).2.1
    obtain ⟨c, hq, hUnb⟩ := ed3IoInv_progress rWords hAt.1 ed3ReadyBioInit_ready
      hAt.2.2.2.2.1 ⟨0, hq0⟩
    have hltc : progGet p c < (ed3CoreTrace rWords c).length := by
      have hle := hAt.2.2.2.1 c
      change progGet p c ≤ (ed3CoreTrace rWords c).length at hle
      by_cases hlt : progGet p c < (ed3CoreTrace rWords c).length
      · exact hlt
      · have heq : progGet p c = (ed3CoreTrace rWords c).length := by omega
        rw [progGet_ioProg, heq, ioPos_length] at hq
        exact absurd hq (Nat.lt_irrefl _)
    have hCommC := hAllComm c hltc
    obtain ⟨_, hltPos, hEl⟩ := ioPos_step_of_true (ed3CoreTrace rWords c) (progGet p c) hltc hCommC
    have hOpEq :
        (ioOfTrace (ed3CoreTrace rWords c))[progGet (ioProg (ed3CoreTrace rWords) p) c]'hq =
        ((ed3CoreTrace rWords c)[progGet p c]'hltc).2 := by
      have h1 : (ioOfTrace (ed3CoreTrace rWords c))[progGet (ioProg (ed3CoreTrace rWords) p) c]'hq =
          (ioOfTrace (ed3CoreTrace rWords c))[ioPos (ed3CoreTrace rWords c) (progGet p c)]'hltPos :=
        by
          congr 1
          exact progGet_ioProg (ed3CoreTrace rWords) p c
      rw [h1, hEl]
    rw [hOpEq] at hUnb
    exact ⟨c, hltc, hUnb⟩

/-- **Per-Core Scheduler-Fair Deadlock-Free Termination
(`ed25519_3bio_fair_terminates_of_coreFair`):**
Under pure per-core scheduler fairness (`ActiveCoresFair evs 7#4`, i.e., every active core `0,1,2`
is scheduled infinitely often — no rank-fairness hypothesis!), every infinite `IsCryptoEnvBioEvent`
trace of the real linked 3-core `ed25519_3core_c{0,1,2}` binaries `LeadsTo` halted Core 0 with exact
`FIFO2 = edScalarmultBaseSpecWords rWords` and 1-word cycle count in `FIFO3`. -/
theorem ed25519_3bio_fair_terminates_of_coreFair {rWords : List (BitVec 32)} {bio0 : BioSystem}
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedEdBaseInputs rWords bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 7#4) :
    LeadsTo (fun _ => True)
      (fun i => Core3Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  kahn3CoreCt_fair_of_progress ed25519_3bio_kahnSpec hr hR
    (fun _ _ hAt hlt0 => ed25519_3bio_kahn_progress hAt hlt0)
    tr evs h0 hEv hStep hFair

/-! ## 7. Constant-Time & Exact `qPicoRv32` (`RtlCycleSoundness`) Cycle Alignment -/

/-- **RTL-Cycle-Balanced Constant-Time Theorem (`ed25519_3bio_constant_time`):**
For ANY two 8-word secret scalars `r₁, r₂` from the same ready 3-core `BioSystem`, there exist
equal-length `.coreStep`-only executions reaching Core 0 halt with identical FIFO/event channel
traces on all 3 cores, identical full retired PC traces on Core 2 & Core 3, identical filtered PC
traces outside `isAddSubCtPc` on Cores 0 & 1, and identical `ed3PicoCycles` counts across all
3 active cores. -/
theorem ed25519_3bio_constant_time {r₁ r₂ : List (BitVec 32)} {bio0 : BioSystem}
    (hr₁ : r₁.length = 8) (hr₂ : r₂.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0) :
    ∃ (evs₁ evs₂ : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
      (∀ ev ∈ evs₂, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs₁ (feedEdBaseInputs r₁ bio0) bioDone₁ ∧
      BioSystemSteps evs₂ (feedEdBaseInputs r₂ bio0) bioDone₂ ∧
      ed25519_3bio_contract.Done bioDone₁ ∧ ed25519_3bio_contract.Done bioDone₂ ∧
      evs₁.length = evs₂.length ∧
      (∀ c : Fin 3,
        ed25519_3bio_contract.commTrace r₁ c = ed25519_3bio_contract.commTrace r₂ c) ∧
      corePcTrace ⟨3, by decide⟩ (feedEdBaseInputs r₁ bio0) evs₁ =
        corePcTrace ⟨3, by decide⟩ (feedEdBaseInputs r₂ bio0) evs₂ ∧
      coreActivePcTrace ⟨2, by decide⟩ (feedEdBaseInputs r₁ bio0) evs₁ =
        coreActivePcTrace ⟨2, by decide⟩ (feedEdBaseInputs r₂ bio0) evs₂ ∧
      (∀ c : Fin 3,
        (coreActivePcTrace (activeCoreId c) (feedEdBaseInputs r₁ bio0) evs₁).filter
          (!isAddSubCtPc c ·) =
        (coreActivePcTrace (activeCoreId c) (feedEdBaseInputs r₂ bio0) evs₂).filter
          (!isAddSubCtPc c ·)) ∧
      (∀ c : Fin 3,
        ed25519_3bio_contract.coreCycles c
          (coreActivePcTrace (activeCoreId c) (feedEdBaseInputs r₁ bio0) evs₁) =
        ed25519_3bio_contract.coreCycles c
          (coreActivePcTrace (activeCoreId c) (feedEdBaseInputs r₂ bio0) evs₂)) :=
  ed25519_3bio_contract.timing_ct_rtl r₁ r₂ bio0 hr₁ hr₂ hReady

/-- True iff the RV32IMC instruction at `pc` in `img` straddles two 32-bit words (`pc % 4 = 2`,
32-bit opcode). Matches `KrakenKit.RtlCycleSoundness.isUnaligned32Img` identically. -/
@[expose] def isUnaligned32Img (img : BioCryptoImage) (pc : BitVec 32) : Bool :=
  pc.getLsbD 1 && ((fetchHalfAt img pc).extractLsb' 0 2 == 3#2)

/-- Exact single-instruction `qPicoRv32.stepFn` clock-cycle formula proved sound against fabricated
`1,202`-FF `qPicoRv32` in `KrakenKit.RtlCycleSoundness.picoStepCycles`. -/
@[expose] def picoStepCyclesRtl (cls : PicoCycleClass) (taken nextU32 tgtU32 : Bool) : Nat :=
  match cls with
  | .alu => 3 + if nextU32 then 1 else 0
  | .load => 5 + if nextU32 then 1 else 0
  | .store => 5 + if nextU32 then 1 else 0
  | .mul => 6 + if nextU32 then 1 else 0
  | .jal => 3 + if tgtU32 then 1 else 0
  | .jalr => 6 + if tgtU32 then 1 else 0
  | .branch =>
    if taken then 5 + (if nextU32 then 1 else 0) + (if tgtU32 then 1 else 0)
    else 3 + if nextU32 then 1 else 0

/-- Exact single-instruction `qPicoRv32` cycle count evaluated purely on `BioCryptoImage`. -/
@[expose] def picoInsnCyclesRtl (img : BioCryptoImage) (pc nextPc : BitVec 32) : Nat :=
  let (sz, cls) := classifyRv32imcAt img pc
  let seqPc := pc + BitVec.ofNat 32 sz
  let taken := nextPc != seqPc
  picoStepCyclesRtl cls taken (isUnaligned32Img img seqPc) (isUnaligned32Img img nextPc)

/-- Exact `qPicoRv32` RTL cycle total over a retired PC trace `pcs` ending at `endPc`.
Matches `KrakenKit.RtlCycleSoundness.picoTraceCyclesImg` identically. -/
@[expose] def picoTraceCyclesRtl (img : BioCryptoImage) : List (BitVec 32) → BitVec 32 → Nat
  | [], _ => 0
  | [pc], endPc => picoInsnCyclesRtl img pc endPc
  | pc :: nxt :: rest, endPc =>
    picoInsnCyclesRtl img pc nxt + picoTraceCyclesRtl img (nxt :: rest) endPc

/-- **Exact `qPicoRv32` RTL 0-Cycle Secret Independence on Core 2:**
Under the exact `qPicoRv32.stepFn` cycle model (`picoTraceCyclesRtl`, matching
`KrakenKit.RtlCycleSoundness.picoTraceCyclesImg`), Core 2 executes the exact same number of
hardware clock cycles on EVERY pair of 8-word secret scalars `r₁, r₂`. -/
theorem ed25519_3bio_core2_exact_rtl_cycles_indep {r₁ r₂ : List (BitVec 32)}
    (hr₁ : r₁.length = 8) (hr₂ : r₂.length = 8) :
    picoTraceCyclesRtl ed25519_3core_c2 ((ed3CoreTrace r₁ 2).map Prod.fst) 0x072a#32 =
    picoTraceCyclesRtl ed25519_3core_c2 ((ed3CoreTrace r₂ 2).map Prod.fst) 0x072a#32 := by
  have hPcs := (ed3CoreTrace_ct_all r₁ r₂ hr₁ hr₂).2.1
  rw [hPcs]

/-- **Exact `qPicoRv32` RTL Cycle Audit of `c0_addsub_ct` & `c1_addsub_ct`:**
Records the exact fabricated-`qPicoRv32` (`RtlCycleSoundness`) cycle counts directly from the
checked-in binaries (`356` vs `352` on Core 0; `353` vs `355` on Core 1), accounting for the
unaligned-32-bit fetch cycle differences while `fe_add_fifo`/`fe_sub_ba_fifo` synchronize in
lockstep across `FIFO0`/`FIFO1` on every limb. -/
theorem ed25519_3bio_addsub_ct_exact_rtl_cycles :
    picoTraceCyclesRtl ed25519_3core_c0 (c0AddSubCtPcs false) 0x05dc#32 = 356 ∧
    picoTraceCyclesRtl ed25519_3core_c0 (c0AddSubCtPcs true)  0x05dc#32 = 352 ∧
    picoTraceCyclesRtl ed25519_3core_c1 (c1AddSubCtPcs false) 0x0514#32 = 353 ∧
    picoTraceCyclesRtl ed25519_3core_c1 (c1AddSubCtPcs true)  0x0514#32 = 355 := by
  decide +kernel

/-! ## 8. Fabricated `1,202`-FF Quartz `qPicoRv32` Multi-Core Hardware Lift (All 3 Active Cores) -/

/-- Reachable single-core `(BioCoreState, BioSharedState)` states along `bioCoreSteps` for active
core `c : Fin 3` of `ed25519_3bio`. -/
@[expose] def Ed25519_3BioCoreReach (c : Fin 3) (st₀ : BioCoreState) (sh₀ : BioSharedState)
    (st : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ stepEnvs : List BioCoreEnv, bioCoreSteps (activeCoreId c) st₀ sh₀ stepEnvs = (st, sh)

/-- **Fabricated `1,202`-FF Quartz `qPicoRv32` Per-Core Full-Run Lift
(`ed25519_3bio_qPicoRv32_core_lift`):**
Instantiates `bioCoreSteps_to_qPicoRv32_crypto` directly onto all 3 active cores `c : Fin 3`
running `ed25519_3core_c{0,1,2}` from ANY reachable `ed25519_3bio` system state `bio` under
arbitrary `BusLive readys` wait states and arbitrary per-cycle `envs`.
Certifies all 3 firmware IMEMs remain intact (`TargetImemsLoaded .ed25519_3bio`),
`NoQuantumAccess` holds, cores 1 & 2 never trap, and whenever Core 0 halts on `qPicoRv32`,
`FIFO2 = edScalarmultBaseSpecWords rWords` and `FIFO3.length = 1`.
ZERO Kraken types in the theorem signature! -/
theorem ed25519_3bio_qPicoRv32_core_lift (c : Fin 3)
    {rWords : List (BitVec 32)} {bio0 bio : BioSystem} {evs : List BioEvent}
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hReach : BioSystemSteps evs (feedEdBaseInputs rWords bio0) bio)
    (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel (activeCoreId c) q₀ (bio.cores.get (activeCoreId c)) bio.shared)
    (hPre : ∀ st sh t, Ed25519_3BioCoreReach c (bio.cores.get (activeCoreId c)) bio.shared st sh →
      StepPrecondStream (activeCoreId c) st sh (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (st' : BioCoreState) (sh' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared stepEnvs =
        (st', sh') ∧
      runPicoCoreStream (activeCoreId c) q₀ bio.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel (activeCoreId c) q' st' sh' ∧
      TargetImemsLoaded .ed25519_3bio sh'.imems ∧
      NoQuantumAccess (activeCoreId c) st' sh' ∧
      (st'.trapped = true →
        c = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let cid := activeCoreId c
  obtain ⟨p0, hAt0⟩ := kahn3Inv_of_bioSystemSteps ed25519_3bio_kahnSpec hr hR hEv hReach
  have hInvNext : ∀ st sh tRd tWb,
      Ed25519_3BioCoreReach c (bio.cores.get cid) bio.shared st sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (st1, sh1, _) := stepCore cid st sh e
      Ed25519_3BioCoreReach c (bio.cores.get cid) bio.shared st1 sh1 := by
    rintro st sh tRd tWb ⟨es, hes⟩
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨es ++ [e], ?_⟩
    have h := bioCoreSteps_append cid (bio.cores.get cid) bio.shared es [e]
    rw [hes] at h
    rw [h]
    rfl
  have hStepsPres : ∀ (es : List BioCoreEnv),
      let (st', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared es
      ∃ p', Kahn3AtCt ed25519_3bio_kahnSpec rWords p'
        { bio with cores := bio.cores.set cid st', shared := sh' } := by
    intro es
    have hGen : ∀ (es : List BioCoreEnv) (b : BioSystem),
        (∃ p, Kahn3AtCt ed25519_3bio_kahnSpec rWords p b) →
        let (st', sh') := bioCoreSteps cid (b.cores.get cid) b.shared es
        ∃ p', Kahn3AtCt ed25519_3bio_kahnSpec rWords p'
          { b with cores := b.cores.set cid st', shared := sh' } := by
      intro es
      induction es with
      | nil =>
        intro b ⟨p, hp⟩
        exact ⟨p, by simpa [bioCoreSteps, vec4_set_get_same] using hp⟩
      | cons e rest ih =>
        intro b ⟨p, hp⟩
        simp only [bioCoreSteps]
        have h1 := kahn3At_stepCore_preserves ed25519_3bio_kahnSpec hp c e
        rcases hsc : stepCore cid (b.cores.get cid) b.shared e with ⟨st1, sh1, _⟩
        rw [hsc] at h1
        dsimp only at h1
        let b1 : BioSystem := { b with cores := b.cores.set cid st1, shared := sh1 }
        have h2 := ih b1 h1
        have hget : b1.cores.get cid = st1 := Vec4.get_set_same b.cores cid st1
        have hsh : b1.shared = sh1 := rfl
        rw [hget, hsh] at h2
        rcases hRes : bioCoreSteps cid st1 sh1 rest with ⟨st', sh'⟩
        rw [hRes] at h2
        dsimp only at h2 ⊢
        simpa [b1, vec4_set_set_same] using h2
    exact hGen es bio ⟨p0, hAt0⟩
  have hSpec : ∀ stepEnvs : List BioCoreEnv, stepEnvs.length = n →
      let (st', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs
      TargetImemsLoaded .ed25519_3bio sh'.imems ∧
      NoQuantumAccess cid st' sh' ∧
      (st'.trapped = true →
        c = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
    intro stepEnvs _
    have hK := hStepsPres stepEnvs
    rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨st', sh'⟩
    rw [hRes] at hK
    dsimp only at hK ⊢
    obtain ⟨p', hp'⟩ := hK
    have hIm : TargetImemsLoaded .ed25519_3bio sh'.imems :=
      targetImems_ed25519_3bio_of_ok sh'.imems fun o =>
        ed25519_3bio_kahnSpec.coreAt_imem rWords o (progGet p' o) _ _ hp'.1 (hp'.2.2.2.1 o)
          (hp'.2.2.2.2.2 o)
    have hAtC : ed25519_3bio_kahnSpec.coreAt rWords c (progGet p' c) st' (sh'.imems.get cid) := by
      have hc := hp'.2.2.2.2.2 c
      dsimp only [cid] at hc ⊢
      rwa [Vec4.get_set_same] at hc
    have hle := hp'.2.2.2.1 c
    have hNq : NoQuantumAccess cid st' sh' := by
      by_cases hlt : progGet p' c < (ed25519_3bio_kahnSpec.tr rWords c).length
      · exact (ed25519_3bio_kahnSpec.coreAt_step rWords c (progGet p' c) hlt st'
          (sh'.imems.get cid) sh' hp'.1 hAtC rfl).2.2.1
      · have heq : progGet p' c = (ed25519_3bio_kahnSpec.tr rWords c).length := by omega
        have hend := (ed25519_3bio_kahnSpec.coreAt_end rWords c st' (sh'.imems.get cid) hp'.1
          (heq ▸ hAtC)).1
        unfold CoreEndState at hend
        by_cases h0 : c.val = 0
        · simp only [h0, ↓reduceIte] at hend
          exact noQuantumAccess_of_trapped cid st' sh' hend
        · simp only [h0, ↓reduceIte] at hend
          exact (hend.2 sh' rfl).1
    refine ⟨hIm, hNq, fun htr => ?_⟩
    by_cases hlt : progGet p' c < (ed25519_3bio_kahnSpec.tr rWords c).length
    · have hnt := (ed25519_3bio_kahnSpec.coreAt_step rWords c (progGet p' c) hlt st'
        (sh'.imems.get cid) sh' hp'.1 hAtC rfl).2.1
      rw [htr] at hnt
      cases hnt
    · have heq : progGet p' c = (ed25519_3bio_kahnSpec.tr rWords c).length := by omega
      have hend := (ed25519_3bio_kahnSpec.coreAt_end rWords c st' (sh'.imems.get cid) hp'.1
        (heq ▸ hAtC)).1
      unfold CoreEndState at hend
      by_cases h0 : c.val = 0
      · have hc0 : c = 0 := Fin.ext h0
        subst hc0
        have hout := ed25519_3bio_kahnSpec.comm_done_out rWords p' sh' hp'.1 hp'.2.2.2.1 heq
          hp'.2.2.2.2.1
        exact ⟨rfl, hout.1, hout.2.2⟩
      · simp only [h0, ↓reduceIte] at hend
        have hnt := hend.1
        rw [htr] at hnt
        cases hnt
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    bioCoreSteps_to_qPicoRv32_crypto cid q₀ (bio.cores.get cid) bio.shared envs readys t0 n
      hlive hrel (Ed25519_3BioCoreReach c (bio.cores.get cid) bio.shared)
      (fun st' sh' => TargetImemsLoaded .ed25519_3bio sh'.imems ∧ NoQuantumAccess cid st' sh' ∧
        (st'.trapped = true → c = 0 ∧
          (sh'.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
          (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1))
      ⟨[], rfl⟩ hPre hInvNext hSpec
  rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨st', sh'⟩
  rw [hRes] at hRun hRel' hPost
  exact ⟨K, stepEnvs, q', st', sh', hK, hLen, hAlign, hRes, hRun, hRel', hPost.1, hPost.2.1,
    hPost.2.2⟩

/-- **Per-Core `qPicoRv32` / `qImemRam` IMEM Framing (`ed25519_3bio_qPicoRv32_imem_frame`):**
Any `CoreBoundaryRel` for active core `c : Fin 3` running `ed25519_3core_c{0,1,2}` is preserved
across arbitrary `BioSharedState` mutations (other cores' IMEM/FIFO/event steps, GPIO, or host
DMA into other regions) that preserve core `c`'s local IMEM. -/
theorem ed25519_3bio_qPicoRv32_imem_frame (c : Fin 3) (q : PicoRv32State) (core : BioCoreState)
    (sh₁ sh₂ : BioSharedState)
    (himem : sh₂.imems.get (activeCoreId c) = sh₁.imems.get (activeCoreId c))
    (hfilter : sh₂.filter = sh₁.filter) (hext : sh₂.extMem = sh₁.extMem)
    (hrel : CoreBoundaryRel (activeCoreId c) q core sh₁) :
    CoreBoundaryRel (activeCoreId c) q core sh₂ :=
  coreBoundaryRel_frame_imem (activeCoreId c) q core sh₁ sh₂ (fun a => by
    unfold bioReadWord32
    rw [himem, hfilter, hext]) hrel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
