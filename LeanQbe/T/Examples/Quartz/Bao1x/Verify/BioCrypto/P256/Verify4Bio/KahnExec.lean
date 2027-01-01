/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.WnafInvMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Data-Dependent 4-Core Kahn Composition Engine (`P256.Verify4Bio.KahnExec`)

Generic 4-core Kahn multi-core composition engine for `p256_verify_4bio_mega`, supporting:
1. Data-dependent variable-time communication traces `commTr inp cid : List BioIoOp` paired
   with rank-decreasing per-core state machines `coreAt inp cid cp rem c im` (uniformly covering
   both single-trace `CoreIoExec` for Cores 1..3 and two-stage `readClk`-branching Core 0).
2. Direct FIFO-to-IMEM writes (`sw x16, off(sp)`) and `FifoPushLatched` pending writebacks
   (`lw x16, off(a1)` when target FIFO is full).
3. All-4-core trapped termination (`MegaAll4Done`).
4. Concrete `.coreStep`-only `BioSystemSteps` execution (`megaKahn_bioSystemSteps`),
   universal deadlock freedom (`megaKahn_deadlock_free`), arbitrary-interleaving safety
   (`megaKahn_safely`), and `AllCoresFair` / `CoreFair` fair termination
   (`megaKahn_fair_terminates`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open Kraken (LeadsTo)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. 4-Core Mega Verifier Input, Host Preload, & Completion Predicate -/

structure MegaInput where
  sWs : L32
  rWs : L32
  zWs : L32
  qxWs : L32
  qyWs : L32
  deriving DecidableEq, Repr

def MegaInput.valid (inp : MegaInput) : Prop :=
  inp.sWs.length = 8 ∧ inp.rWs.length = 8 ∧ inp.zWs.length = 8 ∧
  inp.qxWs.length = 8 ∧ inp.qyWs.length = 8

/-- Host-loaded initial state for the 4-core mega verifier:
- FIFO 0 (`x16`): `sWs ++ rWs ++ zWs` (24 words for Core 0)
- FIFO 1 (`x17`): `qxWs ++ qyWs` (16 words for Core 2)
- FIFO 2 (`x18`), FIFO 3 (`x19`): empty; `eventBits = 0#24`. -/
def megaFeedInputs (inp : MegaInput) (bio : BioSystem) : BioSystem :=
  let fifos1 := bio.shared.fifos.set 0 { entries := inp.sWs ++ inp.rWs ++ inp.zWs }
  let fifos2 := fifos1.set 1 { entries := inp.qxWs ++ inp.qyWs }
  let fifos3 := fifos2.set 2 { entries := [] }
  let fifos4 := fifos3.set 3 { entries := [] }
  { bio with shared := { bio.shared with fifos := fifos4, eventBits := 0#24 } }

/-- All 4 cores are trapped cleanly at their exact `.hword 0x0000` halt PCs. -/
def MegaAll4Done (bio : BioSystem) : Prop :=
  ∀ cid : CoreId, (bio.cores.get cid).trapped = true ∧ (bio.cores.get cid).pc = megaHaltPc cid

/-- Exact 4-core completion postcondition matching `BoringSsl.Ref.ecdsaP256VerifyFixed`. -/
def MegaDonePost (inp : MegaInput) (bio : BioSystem) : Prop :=
  MegaAll4Done bio ∧
  (bio.shared.fifos.get 0).entries = [] ∧
  (bio.shared.fifos.get 1).entries = [] ∧
  (bio.shared.fifos.get 2).entries =
    [MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs] ∧
  (bio.shared.fifos.get 3).entries.length = 1 ∧
  MegaImemsLoaded bio.shared.imems

/-- All 4 cores are scheduled infinitely often. -/
def AllCoresFair (evs : Nat → BioEvent) : Prop :=
  ∀ cid : CoreId, CoreFair evs cid

/-! ## 2. Communication-Indexed `MegaKahn4Spec` & Per-Core Machine Constructors -/

def OpUnblocked (op : BioIoOp) (sh : SSt) : Prop :=
  match op with
  | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
  | .fifoPop fid _ => (sh.fifos.get fid).readable = true
  | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
  | _ => True

/-- Per-core execution step behavior at `(cp, rem)` when `0 < rem`:
either an internal step (`.pure` or `.readClk`, leaving `cp` unchanged) or the next
communication/halt op `cs[cp]` (advancing `cp` by `+1`), always strictly decreasing `rem`. -/
def CoreStepMatches (cid : CoreId) (cs : List BioIoOp) (cp rem : Nat)
    (coreAt : Nat → Nat → CSt → Imem → Prop) (c : CSt) (im : Imem) : Prop :=
  ((∀ sh, sh.imems.get cid = im →
      IoStepMatches cid .pure c sh (fun c' im' => ∃ r' < rem, coreAt cp r' c' im')) ∨
   (∀ sh, sh.imems.get cid = im →
      IoStepMatches cid .readClk c sh (fun c' im' => ∃ r' < rem, coreAt cp r' c' im'))) ∨
  (∃ hk : cp < cs.length, ∀ sh, sh.imems.get cid = im →
    IoStepMatches cid (cs[cp]'hk) c sh (fun c' im' => ∃ r' < rem, coreAt (cp + 1) r' c' im'))

structure CoreExecBundle (cid : CoreId) (cs : List BioIoOp) (P : CSt → Imem → Prop) where
  coreAt : Nat → Nat → CSt → Imem → Prop
  init : ∀ c im, P c im → ∃ r0, coreAt 0 r0 c im
  imem : ∀ cp rem c im, coreAt cp rem c im → MegaImemLoaded cid im
  le : ∀ cp rem c im, coreAt cp rem c im → cp ≤ cs.length
  done : ∀ cp c im, coreAt cp 0 c im →
    cp = cs.length ∧ c.trapped = true ∧ c.pc = megaHaltPc cid
  step : ∀ cp rem c im, 0 < rem → coreAt cp rem c im →
    c.trapped = false ∧ c.pendingWb = none ∧ c.pc.toNat < megaTextBytes cid ∧
    (∀ sh, sh.imems.get cid = im → NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh) ∧
    CoreStepMatches cid cs cp rem coreAt c im

structure MegaKahn4Spec where
  commTr : MegaInput → CoreId → List BioIoOp
  coreAt : MegaInput → CoreId → Nat → Nat → CSt → Imem → Prop
  coreAt_init : ∀ inp bio0 cid, inp.valid →
    CryptoBioReadyState 15#4 MegaImemsLoaded bio0 →
    ∃ r0, coreAt inp cid 0 r0 ((megaFeedInputs inp bio0).cores.get cid)
      ((megaFeedInputs inp bio0).shared.imems.get cid)
  coreAt_imem : ∀ inp cid cp rem c im, inp.valid →
    coreAt inp cid cp rem c im → MegaImemLoaded cid im
  coreAt_le : ∀ inp cid cp rem c im, inp.valid →
    coreAt inp cid cp rem c im → cp ≤ (commTr inp cid).length
  coreAt_done : ∀ inp cid cp c im, inp.valid →
    coreAt inp cid cp 0 c im →
    cp = (commTr inp cid).length ∧ c.trapped = true ∧ c.pc = megaHaltPc cid
  coreAt_step : ∀ inp cid cp rem c im, inp.valid → 0 < rem →
    coreAt inp cid cp rem c im →
    c.trapped = false ∧ c.pendingWb = none ∧ c.pc.toNat < megaTextBytes cid ∧
    (∀ sh, sh.imems.get cid = im → NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh) ∧
    CoreStepMatches cid (commTr inp cid) cp rem (coreAt inp cid) c im
  commInv : MegaInput → Vec4 Nat → SSt → Prop
  comm_eq : ∀ inp cp sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → commInv inp cp sh₁ → commInv inp cp sh₂
  comm_init : ∀ inp bio0, inp.valid →
    CryptoBioReadyState 15#4 MegaImemsLoaded bio0 →
    commInv inp ⟨0, 0, 0, 0⟩ (megaFeedInputs inp bio0).shared
  comm_step : ∀ inp cp sh cid (hk : cp.get cid < (commTr inp cid).length),
    inp.valid → commInv inp cp sh →
    let cp' := cp.set cid (cp.get cid + 1)
    match (commTr inp cid)[cp.get cid]'hk with
    | .pure | .readClk | .halt => commInv inp cp' sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      commInv inp cp' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val, commInv inp cp' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      commInv inp cp' { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask => commInv inp cp' { sh with eventBits := sh.eventBits ||| mask }
    | .evClr mask => commInv inp cp' { sh with eventBits := sh.eventBits &&& ~~~mask }
    | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → commInv inp cp' sh
  comm_done_out : ∀ inp cp sh, inp.valid →
    (∀ cid : CoreId, cp.get cid = (commTr inp cid).length) →
    commInv inp cp sh →
    (sh.fifos.get 0).entries = [] ∧
    (sh.fifos.get 1).entries = [] ∧
    (sh.fifos.get 2).entries =
      [MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs] ∧
    (sh.fifos.get 3).entries.length = 1
  progress : ∀ inp cp sh, inp.valid →
    (∀ cid : CoreId, cp.get cid ≤ (commTr inp cid).length) →
    (∃ cid : CoreId, cp.get cid < (commTr inp cid).length) →
    commInv inp cp sh →
    ∃ cid : CoreId, ∃ hk : cp.get cid < (commTr inp cid).length,
      OpUnblocked ((commTr inp cid)[cp.get cid]'hk) sh

/-- Core `cid` at `(cp, rem)`: either at `coreAt inp cid cp rem`, or latched on a pending FIFO
writeback (`lw x16, off(a1)` blocked on a full FIFO) ready to commit into `(cp + 1, r')`. -/
def CoreAtOrLatched (spec : MegaKahn4Spec) (inp : MegaInput) (cid : CoreId)
    (cp rem : Nat) (c : CSt) (im : Imem) : Prop :=
  spec.coreAt inp cid cp rem c im ∨
  (0 < rem ∧ ∃ (hk : cp < (spec.commTr inp cid).length) (fid : FifoId) (val : W32),
    (spec.commTr inp cid)[cp]'hk = .fifoPush fid val ∧
    MegaImemLoaded cid im ∧
    FifoPushLatched cid fid val c im
      (fun c' im' => ∃ r' < rem, spec.coreAt inp cid (cp + 1) r' c' im'))

def MegaKahnAt (spec : MegaKahn4Spec) (inp : MegaInput) (cp remV : Vec4 Nat)
    (bio : BioSystem) : Prop :=
  inp.valid ∧
  bio.coreEnabled = ⟨true, true, true, true⟩ ∧
  (∀ cid : CoreId, cp.get cid ≤ (spec.commTr inp cid).length) ∧
  spec.commInv inp cp bio.shared ∧
  ∀ cid : CoreId, CoreAtOrLatched spec inp cid (cp.get cid) (remV.get cid)
    (bio.cores.get cid) (bio.shared.imems.get cid)

def MegaKahnInv (spec : MegaKahn4Spec) (inp : MegaInput) (bio : BioSystem) : Prop :=
  ∃ cp remV : Vec4 Nat, MegaKahnAt spec inp cp remV bio

def megaKahnRem (remV : Vec4 Nat) : Nat :=
  remV.get 0 + remV.get 1 + remV.get 2 + remV.get 3

end

/-! ## 3. Generic Constructors from `CoreIoExec` & Two-Stage `readClk` -/

private theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : CSt} {sh : SSt}
    {M₁ M₂ : CSt → Imem → Prop} (h : IoStepMatches cid op c sh M₁)
    (himp : ∀ c' im', M₁ c' im' → M₂ c' im') : IoStepMatches cid op c sh M₂ := by
  cases op with
  | pure =>
    intro env; obtain ⟨c', im', hs, hm⟩ := h env; exact ⟨c', im', hs, himp c' im' hm⟩
  | readClk =>
    intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  | fifoPush fid val =>
    refine ⟨fun hnw env => ?_, fun hw env =>
      let ⟨c', hs, hm⟩ := h.2 hw env; ⟨c', hs, himp c' _ hm⟩⟩
    rcases h.1 hnw env with hb | ⟨cwb, hwb, hpc, htr, hlat⟩
    · exact Or.inl hb
    · refine Or.inr ⟨cwb, hwb, hpc, htr, fun sh1 him1 => ?_⟩
      obtain ⟨hnq, hng, hbl, hst⟩ := hlat sh1 him1
      exact ⟨hnq, hng, hbl, fun hw1 env1 =>
        let ⟨c'', hs1, hm1⟩ := hst hw1 env1; ⟨c'', hs1, himp c'' _ hm1⟩⟩
  | fifoPushAny fid =>
    exact ⟨h.1, fun hw env => let ⟨c', val, hs, hm⟩ := h.2 hw env; ⟨c', val, hs, himp c' _ hm⟩⟩
  | fifoPop fid val =>
    exact ⟨h.1, fun rest he env =>
      let ⟨c', im', hs, hm⟩ := h.2 rest he env; ⟨c', im', hs, himp c' im' hm⟩⟩
  | evSet mask | evClr mask =>
    intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  | evWait mask =>
    exact ⟨h.1, fun hnz env => let ⟨c', hs, hm⟩ := h.2 hnz env; ⟨c', hs, himp c' _ hm⟩⟩
  | halt =>
    intro env; obtain ⟨hs, hm⟩ := h env; exact ⟨hs, himp _ _ hm⟩

private theorem list_take_succ_eq {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (hd :: ·) (ih (Nat.lt_of_succ_lt_succ hk))

private theorem list_drop_eq_cons {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    l.drop k = (l[k]'hk) :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hk)

private theorem commProj_take_le (tr : IoTr) (k : Nat) :
    (commProj (tr.take k)).length ≤ (commProj tr).length := by
  have hsplit : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
  conv => rhs; rw [hsplit]
  rw [commProj_append, List.length_append]
  omega

private theorem commProj_take_succ_comm (tr : IoTr) {k : Nat} (hk : k < tr.length)
    (hc : (tr[k]'hk).2.isComm = true) :
    (commProj (tr.take k)).length < (commProj tr).length ∧
    (commProj tr)[(commProj (tr.take k)).length]'(by
      have hsplit : tr = tr.take k ++ (tr[k]'hk) :: tr.drop (k + 1) := by
        rw [← list_drop_eq_cons tr hk, List.take_append_drop]
      conv => rhs; rw [hsplit]
      rw [commProj_append, commProj, hc]; simp) = (tr[k]'hk).2 ∧
    (commProj (tr.take (k + 1))).length = (commProj (tr.take k)).length + 1 := by
  have hsplit : tr = tr.take k ++ (tr[k]'hk) :: tr.drop (k + 1) := by
    rw [← list_drop_eq_cons tr hk, List.take_append_drop]
  have hcp : commProj tr = commProj (tr.take k) ++ (tr[k]'hk).2 :: commProj (tr.drop (k + 1)) := by
    conv => lhs; rw [hsplit]
    rw [commProj_append, commProj, hc]; rfl
  have hlt : (commProj (tr.take k)).length < (commProj tr).length := by
    rw [hcp, List.length_append, List.length_cons]; omega
  refine ⟨hlt, ?_, ?_⟩
  · simp [hcp]
  · rw [list_take_succ_eq tr hk, commProj_append, commProj, hc, commProj]
    simp

private theorem commProj_take_succ_noncomm (tr : IoTr) {k : Nat} (hk : k < tr.length)
    (hnc : (tr[k]'hk).2.isComm = false) :
    commProj (tr.take (k + 1)) = commProj (tr.take k) := by
  rw [list_take_succ_eq tr hk, commProj_append, commProj, hnc, commProj]
  simp

private theorem exists_upper_bound_bv30 (f : BitVec 30 → Nat) :
    ∃ M : Nat, ∀ x : BitVec 30, f x ≤ M := by
  have h : ∀ n : Nat, ∃ M, ∀ k < n, f (BitVec.ofNat 30 k) ≤ M := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨max M (f (BitVec.ofNat 30 m)), fun k hk => by
        by_cases hkm : k = m
        · subst hkm; exact Nat.le_max_right ..
        · exact Nat.le_trans (hM k (by omega)) (Nat.le_max_left ..)⟩
  obtain ⟨M, hM⟩ := h (2 ^ 30)
  exact ⟨M, fun x => by simpa using hM x.toNat x.isLt⟩

public section

/-- Construct a `CoreExecBundle` from a single `CoreIoExec` (used for Cores 1, 2, 3). -/
noncomputable def coreExecBundle_of_coreIoExec {cid : CoreId} {tr : IoTr} {cs : List BioIoOp}
    {P Q : CSt → Imem → Prop} (hcs : commProj tr = cs) (hex : CoreIoExec cid tr P Q)
    (hQ : ∀ c im, Q c im → c.trapped = true ∧ c.pc = megaHaltPc cid ∧ MegaImemLoaded cid im) :
    CoreExecBundle cid cs P :=
  let hIdx := coreIoExec_to_indexed hex
  let InvAt := hIdx.choose
  let h0 := hIdx.choose_spec.1
  let hEnd := hIdx.choose_spec.2.1
  let hSt := hIdx.choose_spec.2.2
  { coreAt := fun cp rem c im =>
      ∃ k ≤ tr.length, rem = tr.length - k ∧ cp = (commProj (tr.take k)).length ∧ InvAt k c im
    init := fun c im hp => ⟨tr.length, 0, Nat.zero_le _, by simp, by simp [commProj], h0 c im hp⟩
    imem := fun cp rem c im ⟨k, hle, _, _, hi⟩ => by
      by_cases hlt : k < tr.length
      · let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
        exact (hSt k hlt c im sh0 hi (Vec4.get_set_same ..)).2.2.2.1
      · have heq : k = tr.length := by omega
        have hi' : InvAt tr.length c im := heq ▸ hi
        exact (hQ c im (hEnd c im hi')).2.2
    le := fun _ _ _ _ ⟨k, _, _, hcp, _⟩ => by
      rw [hcp, ← hcs]; exact commProj_take_le tr k
    done := fun _ c im ⟨k, hle, hr0, hcp, hi⟩ => by
      have heq : k = tr.length := by omega
      subst heq
      have htk : tr.take tr.length = tr := List.take_length
      have hq := hQ c im (hEnd c im hi)
      exact ⟨by rw [hcp, htk, hcs], hq.1, hq.2.1⟩
    step := fun cp rem c im hpos ⟨k, hle, hrem, hcp, hi⟩ => by
      have hk : k < tr.length := by omega
      let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
      obtain ⟨_, hnt, hnp, _, hlt, _, _, _⟩ := hSt k hk c im sh0 hi (Vec4.get_set_same ..)
      refine ⟨hnt, hnp, hlt, fun sh him =>
        let h := hSt k hk c im sh hi him; ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, ?_⟩
      cases hop : (tr[k]'hk).2 with
      | pure =>
        left; left; intro sh him
        have hnc : (tr[k]'hk).2.isComm = false := by rw [hop]; rfl
        have hio := (hSt k hk c im sh hi him).2.2.2.2.2.2.2
        rw [hop] at hio
        exact ioStepMatches_mono hio fun c' im' hm =>
          ⟨tr.length - (k + 1), by omega, k + 1, by omega, rfl,
            by rw [hcp, commProj_take_succ_noncomm tr hk hnc], hm⟩
      | readClk =>
        left; right; intro sh him
        have hnc : (tr[k]'hk).2.isComm = false := by rw [hop]; rfl
        have hio := (hSt k hk c im sh hi him).2.2.2.2.2.2.2
        rw [hop] at hio
        exact ioStepMatches_mono hio fun c' im' hm =>
          ⟨tr.length - (k + 1), by omega, k + 1, by omega, rfl,
            by rw [hcp, commProj_take_succ_noncomm tr hk hnc], hm⟩
      | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | evWait _ | halt =>
        right
        have hc : (tr[k]'hk).2.isComm = true := by rw [hop]; rfl
        obtain ⟨hltC, hgetC, hlenC⟩ := commProj_take_succ_comm tr hk hc
        have hcpLt : cp < cs.length := by rw [hcp, ← hcs]; exact hltC
        refine ⟨hcpLt, fun sh him => ?_⟩
        have heqOp : cs[cp]'hcpLt = (tr[k]'hk).2 := by
          subst hcs; simpa [hcp] using hgetC
        have hio := (hSt k hk c im sh hi him).2.2.2.2.2.2.2
        rw [heqOp, hop]
        rw [hop] at hio
        exact ioStepMatches_mono hio fun c' im' hm =>
          ⟨tr.length - (k + 1), by omega, k + 1, by omega, rfl,
            by rw [hlenC, ← hcp], hm⟩ }

/-- Construct a `CoreExecBundle` from Core 0's two-stage `readClk`-branching execution:
a fixed prefix `trPre` ending with `∃ clk : BitVec 30, M clk c im`, followed for each
`clk : BitVec 30` by `trPost clk` sharing the exact same communication projection. -/
noncomputable def coreExecBundle_of_twoStage_readClk {cid : CoreId} {trPre : IoTr}
    {cs : List BioIoOp} {P Q : CSt → Imem → Prop} {M : BitVec 30 → CSt → Imem → Prop}
    (hexPre : CoreIoExec cid trPre P (fun c im => ∃ clk : BitVec 30, M clk c im))
    (hPost : ∀ clk : BitVec 30, ∃ trPost : IoTr,
      commProj trPre ++ commProj trPost = cs ∧ CoreIoExec cid trPost (M clk) Q)
    (hQ : ∀ c im, Q c im → c.trapped = true ∧ c.pc = megaHaltPc cid ∧ MegaImemLoaded cid im) :
    CoreExecBundle cid cs P :=
  let hIdxPre := coreIoExec_to_indexed hexPre
  let InvPre := hIdxPre.choose
  let hPre0 := hIdxPre.choose_spec.1
  let hPreEnd := hIdxPre.choose_spec.2.1
  let hPreSt := hIdxPre.choose_spec.2.2
  let trPost : BitVec 30 → IoTr := fun clk => (hPost clk).choose
  let hPostCs : ∀ clk, commProj trPre ++ commProj (trPost clk) = cs :=
    fun clk => (hPost clk).choose_spec.1
  let hIdxPost : ∀ clk, _ := fun clk => coreIoExec_to_indexed (hPost clk).choose_spec.2
  let InvPost : BitVec 30 → Nat → CSt → Imem → Prop := fun clk => (hIdxPost clk).choose
  let hPost0 : ∀ clk c im, M clk c im → InvPost clk 0 c im := fun clk =>
    (hIdxPost clk).choose_spec.1
  let hPostEnd : ∀ clk c im, InvPost clk (trPost clk).length c im → Q c im :=
    fun clk => (hIdxPost clk).choose_spec.2.1
  let hPostSt : ∀ clk (k : Nat) (hk : k < (trPost clk).length) c im sh, _ :=
    fun clk => (hIdxPost clk).choose_spec.2.2
  let hBd := exists_upper_bound_bv30 (fun clk => (trPost clk).length)
  let Mpost := hBd.choose
  let hMpost : ∀ clk, (trPost clk).length ≤ Mpost := hBd.choose_spec
  { coreAt := fun cp rem c im =>
      (∃ k < trPre.length, rem = (trPre.length - k) + Mpost ∧
        cp = (commProj (trPre.take k)).length ∧ InvPre k c im) ∨
      (∃ clk : BitVec 30, ∃ j ≤ (trPost clk).length, rem = (trPost clk).length - j ∧
        cp = (commProj trPre).length + (commProj ((trPost clk).take j)).length ∧
        InvPost clk j c im)
    init := fun c im hp => by
      by_cases h0 : 0 < trPre.length
      · exact ⟨trPre.length + Mpost, Or.inl ⟨0, h0, by simp, rfl, hPre0 c im hp⟩⟩
      · have hlen0 : trPre.length = 0 := by omega
        have h0' : InvPre trPre.length c im := by rw [hlen0]; exact hPre0 c im hp
        obtain ⟨clk, hm⟩ := hPreEnd c im h0'
        have hpreNil : trPre = [] := List.eq_nil_of_length_eq_zero hlen0
        exact ⟨(trPost clk).length, Or.inr ⟨clk, 0, Nat.zero_le _, by simp,
          by simp [hpreNil, commProj], hPost0 clk c im hm⟩⟩
    imem := fun cp rem c im h => by
      rcases h with ⟨k, hlt, _, _, hi⟩ | ⟨clk, j, hle, _, _, hi⟩
      · let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
        exact (hPreSt k hlt c im sh0 hi (Vec4.get_set_same ..)).2.2.2.1
      · by_cases hlt : j < (trPost clk).length
        · let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
          exact (hPostSt clk j hlt c im sh0 hi (Vec4.get_set_same ..)).2.2.2.1
        · have heq : j = (trPost clk).length := by omega
          exact (hQ c im (hPostEnd clk c im (heq ▸ hi))).2.2
    le := fun _ _ _ _ h => by
      rcases h with ⟨k, _, _, hcp, _⟩ | ⟨clk, j, _, _, hcp, _⟩
      · have h1 := commProj_take_le trPre k
        have h2 := congrArg List.length (hPostCs 0#30)
        rw [List.length_append] at h2; omega
      · have h1 := commProj_take_le (trPost clk) j
        have h2 := congrArg List.length (hPostCs clk)
        rw [List.length_append] at h2; omega
    done := fun _ c im h => by
      rcases h with ⟨k, hlt, hr0, _, _⟩ | ⟨clk, j, hle, hr0, hcp, hi⟩
      · omega
      · have heq : j = (trPost clk).length := by omega
        subst heq
        have htk : (trPost clk).take (trPost clk).length = trPost clk := List.take_length
        have hq := hQ c im (hPostEnd clk c im hi)
        have h2 := congrArg List.length (hPostCs clk)
        rw [List.length_append] at h2
        exact ⟨by rw [hcp, htk, ← h2], hq.1, hq.2.1⟩
    step := fun cp rem c im hpos h => by
      rcases h with ⟨k, hk, hrem, hcp, hi⟩ | ⟨clk, j, hle, hrem, hcp, hi⟩
      · let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
        obtain ⟨_, hnt, hnp, _, hlt, _, _, _⟩ := hPreSt k hk c im sh0 hi (Vec4.get_set_same ..)
        refine ⟨hnt, hnp, hlt, fun sh him =>
          let h := hPreSt k hk c im sh hi him; ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, ?_⟩
        have hnext : ∀ (c' : CSt) (im' : Imem), InvPre (k + 1) c' im' →
            ∃ r' < rem,
              (∃ k' < trPre.length, r' = (trPre.length - k') + Mpost ∧
                (commProj (trPre.take (k + 1))).length = (commProj (trPre.take k')).length ∧
                InvPre k' c' im') ∨
              (∃ clk : BitVec 30, ∃ j ≤ (trPost clk).length, r' = (trPost clk).length - j ∧
                (commProj (trPre.take (k + 1))).length =
                  (commProj trPre).length + (commProj ((trPost clk).take j)).length ∧
                InvPost clk j c' im') := by
          intro c' im' hm
          by_cases hk1 : k + 1 < trPre.length
          · exact ⟨(trPre.length - (k + 1)) + Mpost, by omega,
              Or.inl ⟨k + 1, hk1, rfl, rfl, hm⟩⟩
          · have heq : k + 1 = trPre.length := by omega
            have hm' : InvPre trPre.length c' im' := by rw [← heq]; exact hm
            obtain ⟨clk, hmClk⟩ := hPreEnd c' im' hm'
            have htk : trPre.take (k + 1) = trPre := by rw [heq]; exact List.take_length
            exact ⟨(trPost clk).length, by have := hMpost clk; omega,
              Or.inr ⟨clk, 0, Nat.zero_le _, by simp, by simp [htk, commProj],
                hPost0 clk c' im' hmClk⟩⟩
        cases hop : (trPre[k]'hk).2 with
        | pure =>
          left; left; intro sh him
          have hnc : (trPre[k]'hk).2.isComm = false := by rw [hop]; rfl
          have hio := (hPreSt k hk c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono hio fun c' im' hm => by
            have := hnext c' im' hm
            rwa [commProj_take_succ_noncomm trPre hk hnc, ← hcp] at this
        | readClk =>
          left; right; intro sh him
          have hnc : (trPre[k]'hk).2.isComm = false := by rw [hop]; rfl
          have hio := (hPreSt k hk c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono hio fun c' im' hm => by
            have := hnext c' im' hm
            rwa [commProj_take_succ_noncomm trPre hk hnc, ← hcp] at this
        | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | evWait _ | halt =>
          right
          have hc : (trPre[k]'hk).2.isComm = true := by rw [hop]; rfl
          obtain ⟨hltC, hgetC, hlenC⟩ := commProj_take_succ_comm trPre hk hc
          have hcs0 := hPostCs 0#30
          have hcpLt : cp < cs.length := by
            rw [hcp, ← hcs0, List.length_append]; omega
          refine ⟨hcpLt, fun sh him => ?_⟩
          have heqOp : cs[cp]'hcpLt = (trPre[k]'hk).2 := by
            have h1 : (commProj trPre ++ commProj (trPost 0#30))[cp]'(by
                rw [List.length_append]; omega) = (commProj trPre)[cp]'(by omega) :=
              List.getElem_append_left (by omega)
            have h2 : cs[cp]'hcpLt = (commProj trPre)[cp]'(by omega) := by
              simpa [hcs0] using h1
            rw [h2]; simpa [hcp] using hgetC
          have hio := (hPreSt k hk c im sh hi him).2.2.2.2.2.2.2
          rw [heqOp, hop]
          rw [hop] at hio
          exact ioStepMatches_mono hio fun c' im' hm => by
            have := hnext c' im' hm
            rwa [hlenC, ← hcp] at this
      · have hj : j < (trPost clk).length := by omega
        let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
        obtain ⟨_, hnt, hnp, _, hlt, _, _, _⟩ := hPostSt clk j hj c im sh0 hi (Vec4.get_set_same ..)
        refine ⟨hnt, hnp, hlt, fun sh him =>
          let h := hPostSt clk j hj c im sh hi him; ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, ?_⟩
        cases hop : ((trPost clk)[j]'hj).2 with
        | pure =>
          left; left; intro sh him
          have hnc : ((trPost clk)[j]'hj).2.isComm = false := by rw [hop]; rfl
          have hio := (hPostSt clk j hj c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono hio fun c' im' hm =>
            ⟨(trPost clk).length - (j + 1), by omega,
              Or.inr ⟨clk, j + 1, by omega, rfl,
                by rw [hcp, commProj_take_succ_noncomm (trPost clk) hj hnc], hm⟩⟩
        | readClk =>
          left; right; intro sh him
          have hnc : ((trPost clk)[j]'hj).2.isComm = false := by rw [hop]; rfl
          have hio := (hPostSt clk j hj c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono hio fun c' im' hm =>
            ⟨(trPost clk).length - (j + 1), by omega,
              Or.inr ⟨clk, j + 1, by omega, rfl,
                by rw [hcp, commProj_take_succ_noncomm (trPost clk) hj hnc], hm⟩⟩
        | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | evWait _ | halt =>
          right
          have hc : ((trPost clk)[j]'hj).2.isComm = true := by rw [hop]; rfl
          obtain ⟨hltC, hgetC, hlenC⟩ := commProj_take_succ_comm (trPost clk) hj hc
          have hcsC := hPostCs clk
          have hcpLt : cp < cs.length := by
            rw [hcp, ← hcsC, List.length_append]; omega
          refine ⟨hcpLt, fun sh him => ?_⟩
          have heqOp : cs[cp]'hcpLt = ((trPost clk)[j]'hj).2 := by
            let lhs := commProj trPre ++ commProj (trPost clk)
            have h1 : lhs[(commProj trPre).length + (commProj ((trPost clk).take j)).length]'(by
                simp only [lhs, List.length_append]; omega) =
                (commProj (trPost clk))[(commProj ((trPost clk).take j)).length]'hltC := by
              dsimp only [lhs]
              rw [List.getElem_append_right (by omega)]
              simp
            simpa [lhs, hcsC, hcp, hgetC] using h1
          have hio := (hPostSt clk j hj c im sh hi him).2.2.2.2.2.2.2
          rw [heqOp, hop]
          rw [hop] at hio
          exact ioStepMatches_mono hio fun c' im' hm =>
            ⟨(trPost clk).length - (j + 1), by omega,
              Or.inr ⟨clk, j + 1, by omega, rfl,
                by rw [hlenC, hcp, Nat.add_assoc], hm⟩⟩ }

end

/-! ## 4. Internal Kahn Invariant & Step Proofs -/

private theorem vec4_true_get (c : CoreId) : (⟨true, true, true, true⟩ : Vec4 Bool).get c = true :=
    by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_zero_get (c : CoreId) : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem mask15_enabled (bio : BioSystem)
    (h : ∀ c : CoreId, bio.coreEnabled.get c = (15#4).getLsbD c.val) :
    bio.coreEnabled = ⟨true, true, true, true⟩ := by
  rcases bio with ⟨_, ⟨e0, e1, e2, e3⟩, _, _⟩
  have h0 : e0 = true := h 0
  have h1 : e1 = true := h 1
  have h2 : e2 = true := h 2
  have h3 : e3 = true := h 3
  subst h0 h1 h2 h3
  rfl

private theorem megaKahnRem_set_lt (remV : Vec4 Nat) (cid : CoreId) {r' : Nat}
    (hlt : r' < remV.get cid) :
    megaKahnRem (remV.set cid r') < megaKahnRem remV := by
  unfold megaKahnRem
  rcases cid with ⟨n, hn⟩
  rcases remV with ⟨r0, r1, r2, r3⟩
  match n, hn with
  | 0, _ => change r' + r1 + r2 + r3 < r0 + r1 + r2 + r3; change r' < r0 at hlt; omega
  | 1, _ => change r0 + r' + r2 + r3 < r0 + r1 + r2 + r3; change r' < r1 at hlt; omega
  | 2, _ => change r0 + r1 + r' + r3 < r0 + r1 + r2 + r3; change r' < r2 at hlt; omega
  | 3, _ => change r0 + r1 + r2 + r' < r0 + r1 + r2 + r3; change r' < r3 at hlt; omega

private theorem megaKahnAt_viewEq (spec : MegaKahn4Spec) {inp : MegaInput} {cp remV : Vec4 Nat}
    {s₁ s₂ : BioSystem} (hv : BioCryptoViewEq s₁ s₂) (h : MegaKahnAt spec inp cp remV s₁) :
    MegaKahnAt spec inp cp remV s₂ := by
  have hsc : SharedCommStateEq s₁.shared s₂.shared := by
    grind [BioCryptoViewEq, SharedCommStateEq]
  exact ⟨h.1, hv.2.1 ▸ h.2.1, h.2.2.1, spec.comm_eq inp cp _ _ hsc h.2.2.2.1,
    fun cid => hv.1 ▸ hv.2.2.1 ▸ h.2.2.2.2 cid⟩

private theorem megaKahnAt_init (spec : MegaKahn4Spec) {inp : MegaInput} {bio0 : BioSystem}
    (hI : inp.valid) (hR : CryptoBioReadyState 15#4 MegaImemsLoaded bio0) :
    ∃ rem0 : Vec4 Nat, MegaKahnAt spec inp ⟨0, 0, 0, 0⟩ rem0 (megaFeedInputs inp bio0) := by
  obtain ⟨r0, h0⟩ := spec.coreAt_init inp bio0 0 hI hR
  obtain ⟨r1, h1⟩ := spec.coreAt_init inp bio0 1 hI hR
  obtain ⟨r2, h2⟩ := spec.coreAt_init inp bio0 2 hI hR
  obtain ⟨r3, h3⟩ := spec.coreAt_init inp bio0 3 hI hR
  refine ⟨⟨r0, r1, r2, r3⟩, hI, mask15_enabled _ (fun c => hR.1 c),
    fun c => by rw [vec4_zero_get]; exact Nat.zero_le _,
    spec.comm_init inp bio0 hI hR, fun cid => ?_⟩
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl h0
  | 1, _ => exact Or.inl h1
  | 2, _ => exact Or.inl h2
  | 3, _ => exact Or.inl h3

private theorem stepSystem_coreStep_same_of_stepCore (bio : BioSystem) (cid : CoreId)
    (clk : BitVec 30) (hen : bio.coreEnabled.get cid = true) {st}
    (h : stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk } =
      (bio.cores.get cid, bio.shared, st)) :
    (stepSystem bio (.coreStep cid clk)).1 = bio := by
  simp [stepSystem, hen, h, vec4_set_get_same]

/-- Core `cid` is currently unblocked in state `bio`: either at an internal step
(`.pure`/`.readClk`)
or at an unblocked communication step `(commTr inp cid)[cp]`. -/
private def CoreUnblockedAt (spec : MegaKahn4Spec) (inp : MegaInput) (cp remV : Vec4 Nat)
    (bio : BioSystem) (cid : CoreId) : Prop :=
  0 < remV.get cid ∧
  ((∃ _hAt : spec.coreAt inp cid (cp.get cid) (remV.get cid)
        (bio.cores.get cid) (bio.shared.imems.get cid),
      (∀ sh, sh.imems.get cid = bio.shared.imems.get cid →
        IoStepMatches cid .pure (bio.cores.get cid) sh
          (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid) r' c' im')) ∨
      (∀ sh, sh.imems.get cid = bio.shared.imems.get cid →
        IoStepMatches cid .readClk (bio.cores.get cid) sh
          (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid) r' c' im'))) ∨
   ∃ hk : cp.get cid < (spec.commTr inp cid).length,
     OpUnblocked ((spec.commTr inp cid)[cp.get cid]'hk) bio.shared)

private theorem megaKahnAt_step_comm_unblocked (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) (cid : CoreId)
    (clk : BitVec 30) (hpos : 0 < remV.get cid) (hk : cp.get cid < (spec.commTr inp cid).length)
    (hunb : OpUnblocked ((spec.commTr inp cid)[cp.get cid]'hk) bio.shared)
    (hio : IoStepMatches cid ((spec.commTr inp cid)[cp.get cid]'hk) (bio.cores.get cid) bio.shared
      (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid + 1) r' c' im')) :
    ∃ r' < remV.get cid,
      MegaKahnAt spec inp (cp.set cid (cp.get cid + 1)) (remV.set cid r')
        (stepSystem bio (.coreStep cid clk)).1 := by
  have hen : bio.coreEnabled.get cid = true := by rw [h.2.1]; exact vec4_true_get cid
  have hcm := spec.comm_step inp cp bio.shared cid hk h.1 h.2.2.2.1
  have hle' : ∀ c : CoreId,
      (cp.set cid (cp.get cid + 1)).get c ≤ (spec.commTr inp c).length := by
    intro c
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same]; omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact h.2.2.1 c
  have hsys : (stepSystem bio (.coreStep cid clk)).1 =
      let r := stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk }
      { bio with cores := bio.cores.set cid r.1, shared := r.2.1 } := by
    simp [stepSystem, hen]
  have hother : ∀ (r' : Nat) (c' : CSt) (sh' : SSt),
      (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
      spec.coreAt inp cid (cp.get cid + 1) r' c' (sh'.imems.get cid) →
      ∀ o : CoreId, CoreAtOrLatched spec inp o
        ((cp.set cid (cp.get cid + 1)).get o) ((remV.set cid r').get o)
        ((bio.cores.set cid c').get o) (sh'.imems.get o) := by
    intro r' c' sh' ho hself o
    by_cases eqo : o = cid
    · subst eqo; exact Or.inl (by simpa [Vec4.get_set_same] using hself)
    · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo),
        Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
      exact h.2.2.2.2 o
  rw [hsys]
  generalize hop : (spec.commTr inp cid)[cp.get cid]'hk = op at hio hcm hunb
  cases op with
  | pure =>
    obtain ⟨c', im', hst, r', hr', hm'⟩ := hio { clkCount := clk }
    rw [hst]; dsimp only
    exact ⟨r', hr', h.1, h.2.1, hle',
      spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
      hother r' c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
        (by simpa [Vec4.get_set_same] using hm')⟩
  | readClk =>
    obtain ⟨c', hst, r', hr', hm'⟩ := hio { clkCount := clk }
    rw [hst]; exact ⟨r', hr', h.1, h.2.1, hle', hcm, hother r' c' _ (fun _ _ => rfl) hm'⟩
  | fifoPush fid val =>
    obtain ⟨c', hst, r', hr', hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]; exact ⟨r', hr', h.1, h.2.1, hle', hcm hunb, hother r' c' _ (fun _ _ => rfl) hm'⟩
  | fifoPushAny fid =>
    obtain ⟨c', val, hst, r', hr', hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]; exact ⟨r', hr', h.1, h.2.1, hle', hcm hunb val, hother r' c' _ (fun _ _ => rfl) hm'⟩
  | fifoPop fid val =>
    obtain ⟨⟨rest, hent⟩, hcm'⟩ := hcm hunb
    obtain ⟨c', im', hst, r', hr', hm'⟩ := hio.2 rest hent { clkCount := clk }
    rw [hst]; dsimp only
    exact ⟨r', hr', h.1, h.2.1, hle',
      spec.comm_eq inp _
        { bio.shared with fifos := bio.shared.fifos.set fid (bio.shared.fifos.get fid).pop.2 }
        _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm',
      hother r' c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
        (by simpa [Vec4.get_set_same] using hm')⟩
  | evSet mask =>
    obtain ⟨c', hst, r', hr', hm'⟩ := hio { clkCount := clk }
    rw [hst]; exact ⟨r', hr', h.1, h.2.1, hle', hcm, hother r' c' _ (fun _ _ => rfl) hm'⟩
  | evClr mask =>
    obtain ⟨c', hst, r', hr', hm'⟩ := hio { clkCount := clk }
    rw [hst]; exact ⟨r', hr', h.1, h.2.1, hle', hcm, hother r' c' _ (fun _ _ => rfl) hm'⟩
  | evWait mask =>
    obtain ⟨c', hst, r', hr', hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]; exact ⟨r', hr', h.1, h.2.1, hle', hcm hunb, hother r' c' _ (fun _ _ => rfl) hm'⟩
  | halt =>
    obtain ⟨hst, r', hr', hm'⟩ := hio { clkCount := clk }
    rw [hst]; exact ⟨r', hr', h.1, h.2.1, hle', hcm, hother r' _ _ (fun _ _ => rfl) hm'⟩

private theorem megaKahnAt_step_latched_unblocked (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) (cid : CoreId)
    (clk : BitVec 30) (hk : cp.get cid < (spec.commTr inp cid).length) (fid : FifoId) (val : W32)
    (hopEq : (spec.commTr inp cid)[cp.get cid]'hk = .fifoPush fid val)
    (hlat : FifoPushLatched cid fid val (bio.cores.get cid) (bio.shared.imems.get cid)
      (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid + 1) r' c' im'))
    (hw : (bio.shared.fifos.get fid).writable = true) :
    ∃ r' < remV.get cid,
      MegaKahnAt spec inp (cp.set cid (cp.get cid + 1)) (remV.set cid r')
        (stepSystem bio (.coreStep cid clk)).1 := by
  have hen : bio.coreEnabled.get cid = true := by rw [h.2.1]; exact vec4_true_get cid
  have hcm := spec.comm_step inp cp bio.shared cid hk h.1 h.2.2.2.1
  rw [hopEq] at hcm
  have hle' : ∀ c : CoreId,
      (cp.set cid (cp.get cid + 1)).get c ≤ (spec.commTr inp c).length := by
    intro c
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same]; omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact h.2.2.1 c
  obtain ⟨c', hst, r', hr', hm'⟩ := (hlat.2 bio.shared rfl).2.2.2 hw { clkCount := clk }
  have hsys : (stepSystem bio (.coreStep cid clk)).1 =
      { bio with
        cores := bio.cores.set cid c',
        shared := { bio.shared with
          fifos := bio.shared.fifos.set fid ((bio.shared.fifos.get fid).push val) } } := by
    simp [stepSystem, hen, hst]
  rw [hsys]
  refine ⟨r', hr', h.1, h.2.1, hle', hcm hw, fun o => ?_⟩
  by_cases eqo : o = cid
  · subst eqo; exact Or.inl (by simpa [Vec4.get_set_same] using hm')
  · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo),
      Vec4.get_set_of_ne _ (Ne.symm eqo)]
    exact h.2.2.2.2 o

private theorem megaKahnAt_step_internal (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) (cid : CoreId)
    (clk : BitVec 30)
    (hint : IoStepMatches cid .pure (bio.cores.get cid) bio.shared
              (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid) r' c' im') ∨
            IoStepMatches cid .readClk (bio.cores.get cid) bio.shared
              (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid) r' c' im')) :
    ∃ r' < remV.get cid,
      MegaKahnAt spec inp cp (remV.set cid r') (stepSystem bio (.coreStep cid clk)).1 := by
  have hen : bio.coreEnabled.get cid = true := by rw [h.2.1]; exact vec4_true_get cid
  have hsys : (stepSystem bio (.coreStep cid clk)).1 =
      let r := stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk }
      { bio with cores := bio.cores.set cid r.1, shared := r.2.1 } := by
    simp [stepSystem, hen]
  rw [hsys]
  rcases hint with hpure | hclk
  · obtain ⟨c', im', hst, r', hr', hm'⟩ := hpure { clkCount := clk }
    rw [hst]; dsimp only
    refine ⟨r', hr', h.1, h.2.1, h.2.2.1,
      spec.comm_eq inp cp bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h.2.2.2.1, fun o => ?_⟩
    by_cases eqo : o = cid
    · subst eqo; exact Or.inl (by simpa [Vec4.get_set_same] using hm')
    · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo),
        Vec4.get_set_of_ne _ (Ne.symm eqo)]
      exact h.2.2.2.2 o
  · obtain ⟨c', hst, r', hr', hm'⟩ := hclk { clkCount := clk }
    rw [hst]; dsimp only
    refine ⟨r', hr', h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun o => ?_⟩
    by_cases eqo : o = cid
    · subst eqo; exact Or.inl (by simpa [Vec4.get_set_same] using hm')
    · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo)]
      exact h.2.2.2.2 o

private theorem megaKahnAt_coreStep (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) (cid : CoreId)
    (clk : BitVec 30) :
    (MegaKahnAt spec inp cp remV (stepSystem bio (.coreStep cid clk)).1 ∧
      (stepSystem bio (.coreStep cid clk)).1.shared = bio.shared) ∨
    (∃ cp' remV', megaKahnRem remV' < megaKahnRem remV ∧
      MegaKahnAt spec inp cp' remV' (stepSystem bio (.coreStep cid clk)).1) := by
  have hen : bio.coreEnabled.get cid = true := by rw [h.2.1]; exact vec4_true_get cid
  by_cases hpos : 0 < remV.get cid
  · rcases h.2.2.2.2 cid with hAt | ⟨_, hk, fid, val, hopEq, _, hlat⟩
    · have hst := spec.coreAt_step inp cid _ _ _ _ h.1 hpos hAt
      rcases hst.2.2.2.2 with hint | ⟨hk, hioF⟩
      · have hintSh := hint.elim (fun hp => Or.inl (hp bio.shared rfl))
          (fun hc => Or.inr (hc bio.shared rfl))
        obtain ⟨r', hr', hnext⟩ := megaKahnAt_step_internal spec h cid clk hintSh
        exact Or.inr ⟨cp, remV.set cid r', megaKahnRem_set_lt remV cid hr', hnext⟩
      · have hio := hioF bio.shared rfl
        cases hop : (spec.commTr inp cid)[cp.get cid]'hk with
        | fifoPush fid val =>
          rw [hop] at hio
          cases hw : (bio.shared.fifos.get fid).writable with
          | false =>
            left
            rcases hio.1 hw { clkCount := clk } with hblk | ⟨cwb, hwb, _, hlatWb⟩
            · have heq := stepSystem_coreStep_same_of_stepCore bio cid clk hen hblk
              exact ⟨heq.symm ▸ h, congrArg BioSystem.shared heq⟩
            · have hsys : (stepSystem bio (.coreStep cid clk)).1 =
                  { bio with cores := bio.cores.set cid cwb } := by
                simp [stepSystem, hen, hwb]
              rw [hsys]
              refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun o => ?_⟩, rfl⟩
              by_cases eqo : o = cid
              · subst eqo; rw [Vec4.get_set_same]
                exact Or.inr ⟨hpos, hk, fid, val, hop, spec.coreAt_imem inp o _ _ _ _ h.1 hAt,
                  hlatWb⟩
              · rw [Vec4.get_set_of_ne _ (Ne.symm eqo)]; exact h.2.2.2.2 o
          | true =>
            obtain ⟨r', hr', hnext⟩ :=
              megaKahnAt_step_comm_unblocked spec h cid clk hpos hk (by rw [hop]; exact hw)
                (by rw [hop]; exact hio)
            exact Or.inr ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
              megaKahnRem_set_lt remV cid hr', hnext⟩
        | fifoPushAny fid =>
          rw [hop] at hio
          cases hw : (bio.shared.fifos.get fid).writable with
          | false =>
            left
            have heq := stepSystem_coreStep_same_of_stepCore bio cid clk hen (hio.1 hw { clkCount :=
              clk })
            exact ⟨heq.symm ▸ h, congrArg BioSystem.shared heq⟩
          | true =>
            obtain ⟨r', hr', hnext⟩ :=
              megaKahnAt_step_comm_unblocked spec h cid clk hpos hk (by rw [hop]; exact hw)
                (by rw [hop]; exact hio)
            exact Or.inr ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
              megaKahnRem_set_lt remV cid hr', hnext⟩
        | fifoPop fid val =>
          rw [hop] at hio
          cases hr : (bio.shared.fifos.get fid).readable with
          | false =>
            left
            have heq := stepSystem_coreStep_same_of_stepCore bio cid clk hen (hio.1 hr { clkCount :=
              clk })
            exact ⟨heq.symm ▸ h, congrArg BioSystem.shared heq⟩
          | true =>
            obtain ⟨r', hr', hnext⟩ :=
              megaKahnAt_step_comm_unblocked spec h cid clk hpos hk (by rw [hop]; exact hr)
                (by rw [hop]; exact hio)
            exact Or.inr ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
              megaKahnRem_set_lt remV cid hr', hnext⟩
        | evWait mask =>
          rw [hop] at hio
          by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
          · left
            have heq := stepSystem_coreStep_same_of_stepCore bio cid clk hen (hio.1 hz { clkCount :=
              clk })
            exact ⟨heq.symm ▸ h, congrArg BioSystem.shared heq⟩
          · obtain ⟨r', hr', hnext⟩ :=
              megaKahnAt_step_comm_unblocked spec h cid clk hpos hk (by rw [hop]; exact hz)
                (by rw [hop]; exact hio)
            exact Or.inr ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
              megaKahnRem_set_lt remV cid hr', hnext⟩
        | pure | readClk | evSet _ | evClr _ | halt =>
          obtain ⟨r', hr', hnext⟩ :=
            megaKahnAt_step_comm_unblocked spec h cid clk hpos hk (by rw [hop]; trivial) hio
          exact Or.inr ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
            megaKahnRem_set_lt remV cid hr', hnext⟩
    · cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := (hlat.2 bio.shared rfl).2.2.1 hw { clkCount := clk }
        have heq := stepSystem_coreStep_same_of_stepCore bio cid clk hen hblk
        exact ⟨heq.symm ▸ h, congrArg BioSystem.shared heq⟩
      | true =>
        obtain ⟨r', hr', hnext⟩ :=
          megaKahnAt_step_latched_unblocked spec h cid clk hk fid val hopEq hlat hw
        exact Or.inr ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
          megaKahnRem_set_lt remV cid hr', hnext⟩
  · left
    have hr0 : remV.get cid = 0 := by omega
    have htr : (bio.cores.get cid).trapped = true := by
      rcases h.2.2.2.2 cid with hAt | ⟨hpos', _⟩
      · exact (spec.coreAt_done inp cid _ _ _ h.1 (hr0 ▸ hAt)).2.1
      · omega
    have hstepTr : stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk } =
        (bio.cores.get cid, bio.shared, .blocked .trapped) := by
      unfold stepCore; simp [htr]
    have heq := stepSystem_coreStep_same_of_stepCore bio cid clk hen hstepTr
    exact ⟨heq.symm ▸ h, congrArg BioSystem.shared heq⟩

private theorem megaKahnAt_done_iff (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) :
    megaKahnRem remV = 0 ↔ MegaAll4Done bio := by
  have hall0 : megaKahnRem remV = 0 ↔ ∀ cid : CoreId, remV.get cid = 0 := by
    unfold megaKahnRem
    constructor
    · intro hz cid
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => change remV.get 0 = 0; omega
      | 1, _ => change remV.get 1 = 0; omega
      | 2, _ => change remV.get 2 = 0; omega
      | 3, _ => change remV.get 3 = 0; omega
    · intro hall; rw [hall 0, hall 1, hall 2, hall 3]
  rw [hall0]
  constructor
  · intro hall cid
    rcases h.2.2.2.2 cid with hAt | ⟨hpos, _⟩
    · exact (spec.coreAt_done inp cid _ _ _ h.1 (hall cid ▸ hAt)).2
    · have := hall cid; omega
  · intro hdone cid
    by_cases hpos : 0 < remV.get cid
    · rcases h.2.2.2.2 cid with hAt | ⟨_, _, _, _, _, _, hlat⟩
      · have hnt := (spec.coreAt_step inp cid _ _ _ _ h.1 hpos hAt).1
        have := (hdone cid).1; rw [hnt] at this; cases this
      · have := (hdone cid).1; rw [hlat.1] at this; cases this
    · omega

private theorem megaKahnAt_imems (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) :
    MegaImemsLoaded bio.shared.imems := by
  intro cid
  rcases h.2.2.2.2 cid with hAt | ⟨_, _, _, _, _, hld, _⟩
  · exact spec.coreAt_imem inp cid _ _ _ _ h.1 hAt
  · exact hld

private theorem megaKahnAt_donePost (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio)
    (hdone : MegaAll4Done bio) : MegaDonePost inp bio := by
  have hr0 := (megaKahnAt_done_iff spec h).mpr hdone
  have hcpAll : ∀ cid : CoreId, cp.get cid = (spec.commTr inp cid).length := by
    intro cid
    have hrc : remV.get cid = 0 := by
      unfold megaKahnRem at hr0
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => change remV.get 0 = 0; omega
      | 1, _ => change remV.get 1 = 0; omega
      | 2, _ => change remV.get 2 = 0; omega
      | 3, _ => change remV.get 3 = 0; omega
    rcases h.2.2.2.2 cid with hAt | ⟨hpos, _⟩
    · exact (spec.coreAt_done inp cid _ _ _ h.1 (hrc ▸ hAt)).1
    · omega
  obtain ⟨hf0, hf1, hf2, hf3⟩ := spec.comm_done_out inp cp bio.shared h.1 hcpAll h.2.2.2.1
  exact ⟨hdone, hf0, hf1, hf2, hf3, megaKahnAt_imems spec h⟩

private theorem megaKahnAt_noQuantum (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) (cid : CoreId) :
    NoQuantumAccess cid (bio.cores.get cid) bio.shared := by
  by_cases hpos : 0 < remV.get cid
  · rcases h.2.2.2.2 cid with hAt | ⟨_, _, _, _, _, _, hlat⟩
    · exact ((spec.coreAt_step inp cid _ _ _ _ h.1 hpos hAt).2.2.2.1 bio.shared rfl).1
    · exact (hlat.2 bio.shared rfl).1
  · have hr0 : remV.get cid = 0 := by omega
    rcases h.2.2.2.2 cid with hAt | ⟨hpos', _⟩
    · exact noQuantumAccess_of_trapped cid _ _
        (spec.coreAt_done inp cid _ _ _ h.1 (hr0 ▸ hAt)).2.1
    · omega

private theorem megaKahnAt_env_step (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) {ev : BioEvent}
    (hev : IsCryptoEnvBioEvent ev) :
    (MegaKahnAt spec inp cp remV (stepSystem bio ev).1 ∧
      SharedCommStateEq bio.shared (stepSystem bio ev).1.shared) ∨
    (∃ cid clk cp' remV', ev = .coreStep cid clk ∧
      megaKahnRem remV' < megaKahnRem remV ∧
      MegaKahnAt spec inp cp' remV' (stepSystem bio ev).1) := by
  cases ev with
  | coreStep cid clk =>
    rcases megaKahnAt_coreStep spec h cid clk with ⟨hstay, hsh⟩ | ⟨cp', remV', hlt, hadv⟩
    · exact Or.inl ⟨hstay, by rw [hsh]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact Or.inr ⟨cid, clk, cp', remV', rfl, hlt, hadv⟩
  | pinChange pins =>
    have hv := stepSystem_pinChange_viewEq bio pins
    exact Or.inl ⟨megaKahnAt_viewEq spec hv h,
      ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
       hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩⟩
  | quantumTick mask clks =>
    have hq := stepSystem_quantumTick_viewEq bio mask clks
      (fun c _ => megaKahnAt_noQuantum spec h c)
    exact Or.inl ⟨megaKahnAt_viewEq spec hq h,
      ⟨hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
       hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2⟩⟩
  | host _ | dmaReqSet _ => cases hev

private theorem opUnblocked_of_sharedCommEq {op : BioIoOp} {sh₁ sh₂ : SSt}
    (h : SharedCommStateEq sh₁ sh₂) (hu : OpUnblocked op sh₁) : OpUnblocked op sh₂ := by
  cases op with
  | pure | readClk | evSet _ | evClr _ | halt => trivial
  | fifoPush fid _ | fifoPushAny fid | fifoPop fid _ => simpa [OpUnblocked, ← h.1] using hu
  | evWait mask =>
    have hagg : sh₂.aggregatedEvents = sh₁.aggregatedEvents := by
      unfold BioSharedState.aggregatedEvents; rw [h.1, h.2.1, h.2.2.1]
    simpa [OpUnblocked, hagg] using hu

private theorem exists_rem_pos_of_megaKahnRem_pos {remV : Vec4 Nat} (hpos : 0 < megaKahnRem remV) :
    ∃ cid : CoreId, 0 < remV.get cid := by
  unfold megaKahnRem at hpos
  by_cases c0 : 0 < remV.get 0
  · exact ⟨0, c0⟩
  · by_cases c1 : 0 < remV.get 1
    · exact ⟨1, c1⟩
    · by_cases c2 : 0 < remV.get 2
      · exact ⟨2, c2⟩
      · exact ⟨3, by omega⟩

private theorem coreUnblockedAt_advances (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) {cid : CoreId}
    (hu : CoreUnblockedAt spec inp cp remV bio cid) (clk : BitVec 30) :
    ∃ cp' remV', megaKahnRem remV' < megaKahnRem remV ∧
      MegaKahnAt spec inp cp' remV' (stepSystem bio (.coreStep cid clk)).1 := by
  rcases hu with ⟨hrc, ⟨_, hint⟩ | ⟨hk, hunb⟩⟩
  · have hintSh := hint.elim (fun hp => Or.inl (hp bio.shared rfl))
      (fun hc => Or.inr (hc bio.shared rfl))
    obtain ⟨r', hr', hnext⟩ := megaKahnAt_step_internal spec h cid clk hintSh
    exact ⟨cp, remV.set cid r', megaKahnRem_set_lt remV cid hr', hnext⟩
  · rcases h.2.2.2.2 cid with hAt | ⟨_, hk', fid, val, hopEq, _, hlat⟩
    · rcases (spec.coreAt_step inp cid _ _ _ _ h.1 hrc hAt).2.2.2.2 with hint | ⟨hk', hioF⟩
      · have hintSh := hint.elim (fun hp => Or.inl (hp bio.shared rfl))
          (fun hc => Or.inr (hc bio.shared rfl))
        obtain ⟨r', hr', hnext⟩ := megaKahnAt_step_internal spec h cid clk hintSh
        exact ⟨cp, remV.set cid r', megaKahnRem_set_lt remV cid hr', hnext⟩
      · obtain ⟨r', hr', hnext⟩ :=
          megaKahnAt_step_comm_unblocked spec h cid clk hrc hk hunb (hioF bio.shared rfl)
        exact ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
          megaKahnRem_set_lt remV cid hr', hnext⟩
    · rw [hopEq] at hunb
      obtain ⟨r', hr', hnext⟩ :=
        megaKahnAt_step_latched_unblocked spec h cid clk hk' fid val hopEq hlat hunb
      exact ⟨cp.set cid (cp.get cid + 1), remV.set cid r',
        megaKahnRem_set_lt remV cid hr', hnext⟩

private theorem megaKahnAt_exists_unblocked (spec : MegaKahn4Spec) {inp : MegaInput}
    {cp remV : Vec4 Nat} {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio)
    (hpos : 0 < megaKahnRem remV) :
    ∃ cid : CoreId, CoreUnblockedAt spec inp cp remV bio cid := by
  by_cases hexInt : ∃ cid : CoreId, ∃ hrc : 0 < remV.get cid,
      ∃ _hAt : spec.coreAt inp cid (cp.get cid) (remV.get cid)
        (bio.cores.get cid) (bio.shared.imems.get cid),
      (∀ sh, sh.imems.get cid = bio.shared.imems.get cid →
        IoStepMatches cid .pure (bio.cores.get cid) sh
          (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid) r' c' im')) ∨
      (∀ sh, sh.imems.get cid = bio.shared.imems.get cid →
        IoStepMatches cid .readClk (bio.cores.get cid) sh
          (fun c' im' => ∃ r' < remV.get cid, spec.coreAt inp cid (cp.get cid) r' c' im'))
  · obtain ⟨cid, hrc, hAt, hint⟩ := hexInt
    exact ⟨cid, hrc, Or.inl ⟨hAt, hint⟩⟩
  · have hcpLt : ∃ cid : CoreId, cp.get cid < (spec.commTr inp cid).length := by
      obtain ⟨cid, hrc⟩ := exists_rem_pos_of_megaKahnRem_pos hpos
      rcases h.2.2.2.2 cid with hAt | ⟨_, hk, _⟩
      · rcases (spec.coreAt_step inp cid _ _ _ _ h.1 hrc hAt).2.2.2.2 with hint | ⟨hk, _⟩
        · exact absurd ⟨cid, hrc, hAt, hint⟩ hexInt
        · exact ⟨cid, hk⟩
      · exact ⟨cid, hk⟩
    obtain ⟨cid, hk, hunb⟩ := spec.progress inp cp bio.shared h.1 h.2.2.1 hcpLt h.2.2.2.1
    have hrc : 0 < remV.get cid := by
      apply Classical.byContradiction
      intro hle
      have hr0 : remV.get cid = 0 := by omega
      rcases h.2.2.2.2 cid with hAt | ⟨hpos', _⟩
      · have hdone := (spec.coreAt_done inp cid _ _ _ h.1 (hr0 ▸ hAt)).1
        omega
      · omega
    exact ⟨cid, hrc, Or.inr ⟨hk, hunb⟩⟩

public section

/-! ## 5. Universal Deadlock Freedom, `BioSystemSteps`, `Safely`, & `AllCoresFair` Liveness -/

/-- **Universal Deadlock Freedom (`megaKahn_deadlock_free`):**
At ANY reachable 4-core state `MegaKahnAt spec inp cp remV bio` where not all 4 cores have halted,
there exists a core `cid` whose `.coreStep cid clk` strictly decreases `megaKahnRem` for EVERY
clock value `clk`. -/
theorem megaKahn_deadlock_free (spec : MegaKahn4Spec) {inp : MegaInput} {cp remV : Vec4 Nat}
    {bio : BioSystem} (h : MegaKahnAt spec inp cp remV bio) (hnd : ¬ MegaAll4Done bio) :
    ∃ cid : CoreId, 0 < remV.get cid ∧
      ∀ clk : BitVec 30, ∃ cp' remV',
        megaKahnRem remV' < megaKahnRem remV ∧
        MegaKahnAt spec inp cp' remV' (stepSystem bio (.coreStep cid clk)).1 := by
  have hpos : 0 < megaKahnRem remV := by
    apply Classical.byContradiction
    intro hle
    exact hnd ((megaKahnAt_done_iff spec h).mp (by omega))
  obtain ⟨cid, hu⟩ := megaKahnAt_exists_unblocked spec h hpos
  exact ⟨cid, hu.1, fun clk => coreUnblockedAt_advances spec h hu clk⟩

/-- **Concrete `.coreStep`-Only 4-Core `BioSystemSteps` (`megaKahn_bioSystemSteps`):**
Starting from ANY valid input `inp` and ready 4-core `BioSystem`, there exists a finite sequence
of `.coreStep cid clk` events (ZERO `.host _` events!) executing all 4 cores to completion
(`MegaDonePost inp bio'`). -/
theorem megaKahn_bioSystemSteps (spec : MegaKahn4Spec) {inp : MegaInput} {bio0 : BioSystem}
    (hI : inp.valid) (hR : CryptoBioReadyState 15#4 MegaImemsLoaded bio0) :
    ∃ (evs : List BioEvent) (bio' : BioSystem),
      (∀ e ∈ evs, ∃ cid clk, e = .coreStep cid clk) ∧
      BioSystemSteps evs (megaFeedInputs inp bio0) bio' ∧
      MegaDonePost inp bio' := by
  have hgo : ∀ (N : Nat) (cp remV : Vec4 Nat) (bio : BioSystem),
      MegaKahnAt spec inp cp remV bio → megaKahnRem remV ≤ N →
      ∃ (evs : List BioEvent) (bio' : BioSystem),
        (∀ e ∈ evs, ∃ cid clk, e = .coreStep cid clk) ∧
        BioSystemSteps evs bio bio' ∧
        MegaDonePost inp bio' := by
    intro N
    induction N with
    | zero =>
      intro cp remV bio h hrem
      have hdone := (megaKahnAt_done_iff spec h).mp (by omega)
      exact ⟨[], bio, fun _ hm => False.elim (List.not_mem_nil hm), BioSystemSteps.nil bio,
        megaKahnAt_donePost spec h hdone⟩
    | succ m ih =>
      intro cp remV bio h hrem
      by_cases hdone : MegaAll4Done bio
      · exact ⟨[], bio, fun _ hm => False.elim (List.not_mem_nil hm), BioSystemSteps.nil bio,
          megaKahnAt_donePost spec h hdone⟩
      · obtain ⟨cid, _, hstep⟩ := megaKahn_deadlock_free spec h hdone
        obtain ⟨cp', remV', hlt, hnext⟩ := hstep 0#30
        obtain ⟨evs, bio', hcs, hsteps, hpost⟩ := ih cp' remV' _ hnext (by omega)
        refine ⟨.coreStep cid 0#30 :: evs, bio', ?_, .cons rfl hsteps, hpost⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨cid, 0#30, rfl⟩
        · exact hcs e htl
  obtain ⟨rem0, h0⟩ := megaKahnAt_init spec hI hR
  exact hgo (megaKahnRem rem0) _ rem0 _ h0 (Nat.le_refl _)

/-- **Arbitrary-Interleaving Concurrency Safety (`megaKahn_safely`):**
Under ANY interleaving of `.coreStep cid clk`, `.pinChange`, and `.quantumTick`, the 4-core
system maintains `MegaKahnInv` and whenever all 4 cores halt, `MegaDonePost inp bio` holds. -/
theorem megaKahn_safely (spec : MegaKahn4Spec) {inp : MegaInput} {bio0 : BioSystem}
    (hI : inp.valid) (hR : CryptoBioReadyState 15#4 MegaImemsLoaded bio0) :
    Safely cryptoEnvStepTrans (MegaDonePost inp) (megaFeedInputs inp bio0) := by
  obtain ⟨rem0, h0⟩ := megaKahnAt_init spec hI hR
  refine ⟨MegaKahnInv spec inp, ⟨⟨0, 0, 0, 0⟩, rem0, h0⟩, fun bio ⟨cp, remV, hp⟩ => ?_⟩
  by_cases hdone : MegaAll4Done bio
  · exact Or.inl (megaKahnAt_donePost spec hp hdone)
  · right
    refine ⟨fun z => ∃ ev, IsCryptoEnvBioEvent ev ∧ z = (stepSystem bio ev).1,
      fun ev hev => ⟨ev, hev, rfl⟩, ?_⟩
    rintro z ⟨ev, hev, rfl⟩
    rcases megaKahnAt_env_step spec hp hev with ⟨hstay, _⟩ | ⟨_, _, cp', remV', _, _, hadv⟩
    · exact ⟨cp, remV, hstay⟩
    · exact ⟨cp', remV', hadv⟩

/-- **`AllCoresFair` / `CoreFair` Fair Termination (`megaKahn_fair_terminates`):**
Under ANY infinite trace of environment/core events where every core `0..3` is scheduled
infinitely often (`AllCoresFair evs`), the 4-core verifier is guaranteed to terminate in
finitely many steps with `MegaDonePost inp (tr i)`. -/
theorem megaKahn_fair_terminates (spec : MegaKahn4Spec) {inp : MegaInput} {bio0 : BioSystem}
    (hI : inp.valid) (hR : CryptoBioReadyState 15#4 MegaImemsLoaded bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = megaFeedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : AllCoresFair evs) :
    LeadsTo (fun _ => True) (fun i => MegaDonePost inp (tr i)) := by
  classical
  have hInitEx := megaKahnAt_init spec hI hR
  let stepSt : Nat → Vec4 Nat × Vec4 Nat → Vec4 Nat × Vec4 Nat := fun i st =>
    if h : ∃ cp' remV', megaKahnRem remV' < megaKahnRem st.2 ∧
        MegaKahnAt spec inp cp' remV' (tr (i + 1)) then
      (h.choose, h.choose_spec.choose)
    else st
  let stTr : Nat → Vec4 Nat × Vec4 Nat := Nat.rec (⟨0, 0, 0, 0⟩, hInitEx.choose) stepSt
  have hstAt : ∀ i, MegaKahnAt spec inp (stTr i).1 (stTr i).2 (tr i) := by
    intro i
    induction i with
    | zero => rw [h0]; exact hInitEx.choose_spec
    | succ k ih =>
      change MegaKahnAt spec inp (stepSt k (stTr k)).1 (stepSt k (stTr k)).2 (tr (k + 1))
      dsimp only [stepSt]
      split
      · rename_i hex; exact hex.choose_spec.choose_spec.2
      · rename_i hnex
        have hst := megaKahnAt_env_step spec ih (hEv k)
        rw [← hStep k] at hst
        rcases hst with ⟨hstay, _⟩ | ⟨_, _, cp', remV', _, hlt, hadv⟩
        · exact hstay
        · exact absurd ⟨cp', remV', hlt, hadv⟩ hnex
  have hmono : ∀ i, megaKahnRem (stTr (i + 1)).2 ≤ megaKahnRem (stTr i).2 := by
    intro i
    change megaKahnRem (stepSt i (stTr i)).2 ≤ _
    dsimp only [stepSt]
    split
    · rename_i hex; exact Nat.le_of_lt hex.choose_spec.choose_spec.1
    · exact Nat.le_refl _
  have hmonoLe : ∀ a b, a ≤ b → megaKahnRem (stTr b).2 ≤ megaKahnRem (stTr a).2 := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => exact Nat.le_refl _
    | succ m ih => exact Nat.le_trans (hmono (a + m)) ih
  have hstayStep : ∀ k, megaKahnRem (stTr (k + 1)).2 = megaKahnRem (stTr k).2 →
      stTr (k + 1) = stTr k ∧ SharedCommStateEq (tr k).shared (tr (k + 1)).shared ∧
      ∀ cid, CoreUnblockedAt spec inp (stTr k).1 (stTr k).2 (tr k) cid →
        CoreUnblockedAt spec inp (stTr (k + 1)).1 (stTr (k + 1)).2 (tr (k + 1)) cid := by
    intro k heq
    have hno : ¬ ∃ cp' remV', megaKahnRem remV' < megaKahnRem (stTr k).2 ∧
        MegaKahnAt spec inp cp' remV' (tr (k + 1)) := by
      intro hex
      have hstEq : stTr (k + 1) = (hex.choose, hex.choose_spec.choose) := by
        change stepSt k (stTr k) = _; dsimp only [stepSt]; rw [dite_eq_left hex]
      have hlt := hex.choose_spec.choose_spec.1
      rw [hstEq] at heq; dsimp only at heq; omega
    have hstEq : stTr (k + 1) = stTr k := by
      change stepSt k (stTr k) = _; dsimp only [stepSt]; rw [dite_eq_right hno]
    have hshEq : SharedCommStateEq (tr k).shared (tr (k + 1)).shared := by
      have hst := megaKahnAt_env_step spec (hstAt k) (hEv k)
      rw [← hStep k] at hst
      rcases hst with ⟨_, hsh⟩ | ⟨_, _, cp', remV', _, hlt, hadv⟩
      · exact hsh
      · exact absurd ⟨cp', remV', hlt, hadv⟩ hno
    refine ⟨hstEq, hshEq, fun cid hcan => ?_⟩
    rw [hstEq]
    have hCoreSame : (tr (k + 1)).cores.get cid = (tr k).cores.get cid ∧
        (tr (k + 1)).shared.imems.get cid = (tr k).shared.imems.get cid := by
      cases hevk : evs k with
      | coreStep cid' clk' =>
        by_cases heqc : cid' = cid
        · subst heqc
          obtain ⟨cp', remV', hlt, hadv⟩ := coreUnblockedAt_advances spec (hstAt k) hcan clk'
          rw [← hevk, ← hStep k] at hadv
          exact absurd ⟨cp', remV', hlt, hadv⟩ hno
        · have hAtK := hstAt k
          have hen' : (tr k).coreEnabled.get cid' = true := by
            rw [hAtK.2.1]; exact vec4_true_get cid'
          have hstepK := megaKahnAt_coreStep spec hAtK cid' clk'
          rw [← hevk, ← hStep k] at hstepK
          rcases hstepK with ⟨_, hsh⟩ | ⟨cp', remV', hlt, hadv⟩
          · refine ⟨?_, congrArg (fun s => s.imems.get cid) hsh⟩
            rw [hStep k, hevk]
            simp only [stepSystem, hen', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact Vec4.get_set_of_ne _ heqc _
          · exact absurd ⟨cp', remV', hlt, hadv⟩ hno
      | pinChange pins =>
        have hv := stepSystem_pinChange_viewEq (tr k) pins
        rw [hStep k, hevk]; exact ⟨congrArg (fun v => v.get cid) hv.1.symm,
          congrArg (fun v => v.get cid) hv.2.2.1.symm⟩
      | quantumTick mask clks =>
        have hq := stepSystem_quantumTick_viewEq (tr k) mask clks
          (fun c _ => megaKahnAt_noQuantum spec (hstAt k) c)
        rw [hStep k, hevk]; exact ⟨congrArg (fun v => v.get cid) hq.1.symm,
          congrArg (fun v => v.get cid) hq.2.2.1.symm⟩
      | host _ | dmaReqSet _ => have := hEv k; rw [hevk] at this; cases this
    rcases hcan with ⟨hrc, ⟨hAt, hint⟩ | ⟨hk, hunb⟩⟩
    · refine ⟨hrc, Or.inl ⟨?_, ?_⟩⟩
      · rw [hCoreSame.1, hCoreSame.2]; exact hAt
      · rw [hCoreSame.1, hCoreSame.2]; exact hint
    · exact ⟨hrc, Or.inr ⟨hk, opUnblocked_of_sharedCommEq hshEq hunb⟩⟩
  have hstayRange : ∀ a b, a ≤ b → megaKahnRem (stTr b).2 = megaKahnRem (stTr a).2 →
      ∀ cid, CoreUnblockedAt spec inp (stTr a).1 (stTr a).2 (tr a) cid →
        CoreUnblockedAt spec inp (stTr b).1 (stTr b).2 (tr b) cid := by
    intro a b hab heq cid hu
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact hu
    | succ m ih =>
      have h1 := hmono (a + m)
      have h2 := hmonoLe a (a + m) (by omega)
      have hadd : a + (m + 1) = a + m + 1 := by omega
      rw [hadd] at heq ⊢
      have hmEq : megaKahnRem (stTr (a + m)).2 = megaKahnRem (stTr a).2 := by omega
      exact (hstayStep (a + m) (by omega)).2.2 cid (ih hmEq)
  refine Kraken.leadsTo_rank (fun i => megaKahnRem (stTr i).2) fun n i ⟨_, hrn⟩ => ?_
  cases n with
  | zero =>
    have hdone := (megaKahnAt_done_iff spec (hstAt i)).mp hrn
    exact ⟨i, Nat.le_refl _, Or.inl (megaKahnAt_donePost spec (hstAt i) hdone)⟩
  | succ m =>
    have hpos : 0 < megaKahnRem (stTr i).2 := by omega
    obtain ⟨cid, hu⟩ := megaKahnAt_exists_unblocked spec (hstAt i) hpos
    obtain ⟨j, hij, clk, hevj⟩ := hFair cid i
    by_cases hlt : megaKahnRem (stTr j).2 < m + 1
    · exact ⟨j, hij, Or.inr ⟨trivial, hlt⟩⟩
    · have hleJ := hmonoLe i j hij
      have heqJ : megaKahnRem (stTr j).2 = megaKahnRem (stTr i).2 := by omega
      have huJ := hstayRange i j hij heqJ cid hu
      obtain ⟨cp', remV', hdrop, hadv⟩ := coreUnblockedAt_advances spec (hstAt j) huJ clk
      rw [← hevj, ← hStep j] at hadv
      have hex : ∃ cp' remV', megaKahnRem remV' < megaKahnRem (stTr j).2 ∧
          MegaKahnAt spec inp cp' remV' (tr (j + 1)) := ⟨cp', remV', hdrop, hadv⟩
      have hltNext : megaKahnRem (stTr (j + 1)).2 < megaKahnRem (stTr j).2 := by
        change megaKahnRem (stepSt j (stTr j)).2 < _
        dsimp only [stepSt]; rw [dite_eq_left hex]
        exact hex.choose_spec.choose_spec.1
      exact ⟨j + 1, by omega, Or.inr ⟨trivial, by omega⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
