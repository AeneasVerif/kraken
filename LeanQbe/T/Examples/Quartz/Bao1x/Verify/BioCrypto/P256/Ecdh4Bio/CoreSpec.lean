/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsEcdh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Zero-Kraken-TCB Per-Core Image Geometry & `CoreObsIoExec` (`Ecdh4Bio.CoreSpec`)

Pure `BioIsa`-level foundation (ZERO `Kraken.RISCV.*` imports) for all 4 linked Baochip-1x
RV32IMC+Zmmul+BIO firmware images `p256_ecdh_4core_c{0,1,2,3}`:
1. Exact per-core geometry (`coreTextBytes`, `coreRodataWord`, `coreRodataLen`, `coreImageWords`,
   `coreStackBase`, `coreStackWord`, `coreEndPc`) and `coreImemLoaded`.
2. Pure word-memory framing (`imemAgreeOutside`, `readWords`) over `BioIsa.Imem`.
3. Single-core IO + `(pc, memAccess)` execution judgment `CoreObsIoExec` over `BioIsa.stepCore`,
   plus `CoreEndState` and `coreObsIoExec_to_indexed_imem` for 4-core Kahn composition.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Exact 4-Core Image Geometry & End PCs -/

/-- Exact `.text` byte size of `p256_ecdh_4core_c{0,1,2,3}`. -/
def coreTextBytes (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 3376
  | 1 => 3530
  | 2 => 3520
  | _ => 3428

/-- Exact `.text` halfword count of `p256_ecdh_4core_c{0,1,2,3}`. -/
def coreHwLen (cid : CoreId) : Nat := coreTextBytes cid / 2

/-- Exact 32-bit word index of `.rodata` base for core `cid`. -/
def coreRodataWord (cid : CoreId) : Nat := (coreHwLen cid + 1) / 2

/-- Exact `.rodata` 32-bit word count for core `cid`. -/
def coreRodataLen (cid : CoreId) : Nat :=
  match cid.val with
  | 1 => 0
  | _ => 16

/-- Total 32-bit image words (`.text` + pad + `.rodata`) for core `cid`. -/
def coreImageWords (cid : CoreId) : Nat := coreRodataWord cid + coreRodataLen cid

/-- Lowest stack byte address (`0x1000 - peakStackBytes`) for core `cid`. -/
def coreStackBase (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 0x0d90
  | 1 => 0x0dd0
  | 2 => 0x0f30
  | _ => 0x0e10

/-- Lowest stack 32-bit word index (`coreStackBase cid / 4`) for core `cid`. -/
def coreStackWord (cid : CoreId) : Nat := coreStackBase cid / 4

/-- Terminal PC for core `cid`: Core 0 `.hword 0x0000` halt trap (`0x0210`), Cores 1–3 self-loop
park PCs (`0x0176`, `0x0098`, `0x01c2`). -/
def coreEndPc (cid : CoreId) : BitVec 32 :=
  match cid.val with
  | 0 => 0x0210#32
  | 1 => 0x0176#32
  | 2 => 0x0098#32
  | _ => 0x01c2#32

theorem fin4_cases (cid : CoreId) : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

theorem coreImageWords_le_stackWord (cid : CoreId) :
    coreImageWords cid ≤ coreStackWord cid := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem coreStackWord_lt_1024 (cid : CoreId) : coreStackWord cid < 1024 := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem coreTextBytes_lt_0x1000 (cid : CoreId) : coreTextBytes cid < 0x1000 := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem coreTextBytes_even (cid : CoreId) : coreTextBytes cid % 2 = 0 := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

theorem coreStackBase_mod4 (cid : CoreId) : coreStackBase cid % 4 = 0 := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

/-! ## 2. Pure Word-Memory Framing & Stack-Address Helpers -/

/-- Two 4 KiB IMEMs agree on every word outside `[lo, hi)`. -/
def imemAgreeOutside (im0 im1 : Imem) (lo hi : Nat) : Prop :=
  ∀ i : Nat, i < 1024 → (i < lo ∨ hi ≤ i) →
    im1.readWord (BitVec.ofNat 10 i) = im0.readWord (BitVec.ofNat 10 i)

theorem imemAgreeOutside_refl (im : Imem) (lo hi : Nat) : imemAgreeOutside im im lo hi :=
  fun _ _ _ => rfl

theorem imemAgreeOutside_trans {im0 im1 im2 : Imem} {lo hi : Nat}
    (h1 : imemAgreeOutside im0 im1 lo hi) (h2 : imemAgreeOutside im1 im2 lo hi) :
    imemAgreeOutside im0 im2 lo hi :=
  fun i hi1024 hout => (h2 i hi1024 hout).trans (h1 i hi1024 hout)

theorem imemAgreeOutside_writeWord (im : Imem) {lo hi idx : Nat} (w : BitVec 32)
    (hlo : lo ≤ idx) (hhi : idx < hi) (h1024 : idx < 1024) :
    imemAgreeOutside im (im.writeWord (BitVec.ofNat 10 idx) w) lo hi := by
  intro i hi1024 hout
  have hne : BitVec.ofNat 10 i ≠ BitVec.ofNat 10 idx := by
    intro heq
    have hv := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hv
    rw [Nat.mod_eq_of_lt hi1024, Nat.mod_eq_of_lt h1024] at hv
    omega
  exact WordMem.readWord_writeWord_ne im (Ne.symm hne) w

/-- Read `n` consecutive 32-bit words from `im` starting at word index `w0`. -/
def readWords (im : Imem) (w0 : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => im.readWord (BitVec.ofNat 10 w0) :: readWords im (w0 + 1) n

theorem readWords_length (im : Imem) (w0 n : Nat) : (readWords im w0 n).length = n := by
  induction n generalizing w0 with
  | zero => rfl
  | succ k ih => simp [readWords, ih]

theorem readWords_eq_of_agreeOutside {im0 im1 : Imem} {lo hi w0 n : Nat}
    (h : imemAgreeOutside im0 im1 lo hi) (hfit : w0 + n ≤ 1024)
    (hdisj : w0 + n ≤ lo ∨ hi ≤ w0) :
    readWords im1 w0 n = readWords im0 w0 n := by
  induction n generalizing w0 with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : im1.readWord (BitVec.ofNat 10 w0) = im0.readWord (BitVec.ofNat 10 w0) :=
      h w0 (by omega) (by omega)
    rw [h0, ih (by omega) (by omega)]

theorem imemMatchesImage_of_agreeOutside (cid : CoreId) {im0 im1 : Imem}
    (h0 : ImemMatchesImage im0 (imgOfCore cid))
    (hag : imemAgreeOutside im0 im1 (coreStackWord cid) 1024) :
    ImemMatchesImage im1 (imgOfCore cid) := by
  have hlen : (imemWordsOfImage (imgOfCore cid)).length = coreImageWords cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide +kernel
  have hle := coreImageWords_le_stackWord cid
  have hlt := coreStackWord_lt_1024 cid
  intro i hi
  rw [hag i (by omega) (.inl (by omega))]
  exact h0 i hi

/-- Core `cid`'s local stack address predicate (`[coreStackBase cid, 0x1000)`, 4-byte aligned). -/
def isCoreStackAddr (cid : CoreId) (a : BitVec 32) : Prop :=
  coreStackBase cid ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 4 = 0

/-- Local 4 KiB SRAM word address predicate (`a < 0x1000`, 4-byte aligned). -/
def isLocalWordAddr (a : BitVec 32) : Prop :=
  a.toNat < 0x1000 ∧ a.toNat % 4 = 0

/-! ## 3. Single-Core IO + `(pc, memAccess)` Execution Judgment (`CoreObsIoExec`) -/

/-- Secret-erased communication channel/event kind (excludes data payloads). -/
inductive BioCommKind where
  | pure
  | readClk
  | fifoPush (fid : FifoId)
  | fifoPop (fid : FifoId)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Single-step BIO IO operation for `CoreObsIoExec`. -/
inductive BioIoOp where
  | pure
  | readClk
  | fifoPush (fid : FifoId) (val : BitVec 32)
  | fifoPushAny (fid : FifoId)
  | fifoPop (fid : FifoId) (val : BitVec 32)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Erase secret data values from a `BioIoOp`, leaving only public channel/event shape. -/
def BioIoOp.commKind : BioIoOp → BioCommKind
  | .pure => .pure
  | .readClk => .readClk
  | .fifoPush fid _ => .fifoPush fid
  | .fifoPushAny fid => .fifoPush fid
  | .fifoPop fid _ => .fifoPop fid
  | .evSet mask => .evSet mask
  | .evClr mask => .evClr mask
  | .evWait mask => .evWait mask
  | .halt => .halt

/-- Single-step observable + IO specification: `(pc, memAccess, ioOp)`. -/
abbrev CoreStepSpec := BitVec 32 × Option (Bool × BitVec 32 × Nat) × BioIoOp

/-- Public observable projection of a `CoreStepSpec`: `(pc, memAccess, commKind)`. -/
def CoreStepSpec.pubObs (s : CoreStepSpec) :
    BitVec 32 × Option (Bool × BitVec 32 × Nat) × BioCommKind :=
  (s.1, s.2.1, s.2.2.commKind)

/-- Single-step `BioIsa.stepCore` transition law for a `BioIoOp` on core `cid`. -/
def IoStepMatches (cid : CoreId) (op : BioIoOp) (c : BioCoreState) (sh : BioSharedState)
    (M : BioCoreState → Imem → Prop) : Prop :=
  match op with
  | .pure =>
    ∀ env : BioCoreEnv, ∃ c' im',
      stepCore cid c sh env = (c', { sh with imems := sh.imems.set cid im' }, .stepped) ∧
      imemAgreeOutside (sh.imems.get cid) im' (coreStackWord cid) 1024 ∧
      M c' im'
  | .readClk =>
    ∀ env : BioCoreEnv, ∃ c',
      stepCore cid c sh env = (c', sh, .stepped) ∧ M c' (sh.imems.get cid)
  | .fifoPush fid val =>
    ((sh.fifos.get fid).writable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      ∀ env : BioCoreEnv, ∃ c',
        stepCore cid c sh env =
          (c', { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }, .stepped) ∧
        M c' (sh.imems.get cid))
  | .fifoPushAny fid =>
    ((sh.fifos.get fid).writable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoFull fid))) ∧
    ((sh.fifos.get fid).writable = true →
      ∀ env : BioCoreEnv, ∃ c' val,
        stepCore cid c sh env =
          (c', { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }, .stepped) ∧
        M c' (sh.imems.get cid))
  | .fifoPop fid val =>
    ((sh.fifos.get fid).readable = false →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked (.fifoEmpty fid))) ∧
    (∀ rest, (sh.fifos.get fid).entries = val :: rest →
      ∀ env : BioCoreEnv, ∃ c',
        stepCore cid c sh env =
          (c', { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) ∧
        M c' (sh.imems.get cid))
  | .evSet mask =>
    ∀ env : BioCoreEnv, ∃ c',
      stepCore cid c sh env = (c', { sh with eventBits := sh.eventBits ||| mask }, .stepped) ∧
      M c' (sh.imems.get cid)
  | .evClr mask =>
    ∀ env : BioCoreEnv, ∃ c',
      stepCore cid c sh env = (c', { sh with eventBits := sh.eventBits &&& ~~~mask }, .stepped) ∧
      M c' (sh.imems.get cid)
  | .evWait mask =>
    ((mask &&& sh.aggregatedEvents) = 0#32 →
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .blocked .event)) ∧
    ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
      ∀ env : BioCoreEnv, ∃ c',
        stepCore cid c sh env = (c', sh, .stepped) ∧ M c' (sh.imems.get cid))
  | .halt =>
    ∀ env : BioCoreEnv,
      stepCore cid c sh env = ({ c with trapped := true }, sh, .trapped) ∧
      M { c with trapped := true } (sh.imems.get cid)

/-- Multi-step single-core execution judgment recording exact `(pc, memAccess, ioOp)` at every
instruction over pure `BioIsa.stepCore`. -/
inductive CoreObsIoExec (cid : CoreId) :
    List CoreStepSpec →
    (BioCoreState → Imem → Prop) →
    (BioCoreState → Imem → Prop) → Prop where
  | nil {P Q : BioCoreState → Imem → Prop} :
      (∀ c im, P c im → Q c im) →
      CoreObsIoExec cid [] P Q
  | step {pc : BitVec 32} {mem : Option (Bool × BitVec 32 × Nat)} {op : BioIoOp}
      {rest : List CoreStepSpec} {P M Q : BioCoreState → Imem → Prop} :
      (∀ c im sh, P c im → sh.imems.get cid = im →
        c.pc = pc ∧ c.trapped = false ∧
        bioCoreMemAccess cid c sh = mem ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid op c sh M) →
      CoreObsIoExec cid rest M Q →
      CoreObsIoExec cid ((pc, mem, op) :: rest) P Q

theorem CoreObsIoExec.trans {cid : CoreId} {tr1 tr2 : List CoreStepSpec}
    {P M Q : BioCoreState → Imem → Prop}
    (h1 : CoreObsIoExec cid tr1 P M) (h2 : CoreObsIoExec cid tr2 M Q) :
    CoreObsIoExec cid (tr1 ++ tr2) P Q := by
  induction h1 with
  | nil hPQ =>
    cases h2 with
    | nil hMQ => exact .nil fun c im hp => hMQ c im (hPQ c im hp)
    | step hs hrest => exact .step (fun c im sh hp him => hs c im sh (hPQ c im hp) him) hrest
  | step hs _ ih => exact .step hs (ih h2)

theorem CoreObsIoExec.conseq {cid : CoreId} {tr : List CoreStepSpec}
    {P P' Q Q' : BioCoreState → Imem → Prop}
    (hP : ∀ c im, P' c im → P c im)
    (h : CoreObsIoExec cid tr P Q)
    (hQ : ∀ c im, Q c im → Q' c im) :
    CoreObsIoExec cid tr P' Q' := by
  simpa using (CoreObsIoExec.nil hP).trans (h.trans (CoreObsIoExec.nil hQ))

theorem CoreObsIoExec.single {cid : CoreId} {pc : BitVec 32}
    {mem : Option (Bool × BitVec 32 × Nat)} {op : BioIoOp}
    {P Q : BioCoreState → Imem → Prop}
    (hs : ∀ c im sh, P c im → sh.imems.get cid = im →
      c.pc = pc ∧ c.trapped = false ∧
      bioCoreMemAccess cid c sh = mem ∧
      NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
      IoStepMatches cid op c sh Q) :
    CoreObsIoExec cid [(pc, mem, op)] P Q :=
  .step hs (.nil fun _ _ h => h)

/-- Terminal state for core `cid`:
- Core 0 has cleanly trapped at `pc = 0x0210#32` (so `bioCoreMemAccess = none`),
- Cores 1–3 are parked at `coreEndPc cid` (`c.j .Lc*_done`), with `bioCoreMemAccess = none`
  and self-loop stutter `stepCore cid c sh env = (c, sh, .stepped)`. -/
def CoreEndState (cid : CoreId) (c : BioCoreState) (im : Imem) : Prop :=
  c.pc = coreEndPc cid ∧
  if cid = 0 then c.trapped = true
  else c.trapped = false ∧
    ∀ sh, sh.imems.get cid = im →
      bioCoreMemAccess cid c sh = none ∧
      NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
      ∀ env : BioCoreEnv, stepCore cid c sh env = (c, sh, .stepped)

/-- Convert `CoreObsIoExec` into an indexed per-step state predicate `InvAt : Nat → ...` preserving
`ImemMatchesImage im (imgOfCore cid)` at every step `0..tr.length`. -/
theorem coreObsIoExec_to_indexed_imem {cid : CoreId} {tr : List CoreStepSpec}
    {P Q : BioCoreState → Imem → Prop} (h : CoreObsIoExec cid tr P Q) :
    ∃ InvAt : Nat → BioCoreState → Imem → Prop,
      (∀ c im, P c im → ImemMatchesImage im (imgOfCore cid) → InvAt 0 c im) ∧
      (∀ k c im, k ≤ tr.length → InvAt k c im → ImemMatchesImage im (imgOfCore cid)) ∧
      (∀ c im, InvAt tr.length c im → Q c im) ∧
      (∀ (k : Nat) (hk : k < tr.length) c im sh,
        InvAt k c im → sh.imems.get cid = im →
        c.pc = (tr[k]'hk).1 ∧ c.trapped = false ∧
        bioCoreMemAccess cid c sh = (tr[k]'hk).2.1 ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid (tr[k]'hk).2.2 c sh (InvAt (k + 1))) := by
  induction h with
  | @nil P Q hPQ =>
    refine ⟨fun _ c im => P c im ∧ ImemMatchesImage im (imgOfCore cid),
      fun _ _ hp him => ⟨hp, him⟩,
      fun _ _ _ _ h => h.2,
      fun c im h => hPQ c im h.1,
      fun _ hk => nomatch hk⟩
  | @step pc mem op rest P M Q hstep _ ih =>
    rcases ih with ⟨InvR, hR0, hRIm, hREnd, hRStep⟩
    refine ⟨fun k c im => match k with
        | 0 => P c im ∧ ImemMatchesImage im (imgOfCore cid)
        | k' + 1 => InvR k' c im,
      fun _ _ hp him => ⟨hp, him⟩,
      fun k c im hk hinv => by
        cases k with
        | zero => exact hinv.2
        | succ k' => exact hRIm k' c im (Nat.le_of_succ_le_succ hk) hinv,
      fun c im hinv => hREnd c im hinv,
      fun k hk c im sh hinv him => ?_⟩
    cases k with
    | zero =>
      rcases hstep c im sh hinv.1 him with ⟨hpc, hnt, hmem, hnq, hng, hio⟩
      refine ⟨hpc, hnt, hmem, hnq, hng, ?_⟩
      cases op with
      | pure =>
        intro env
        rcases hio env with ⟨c', im', hsc, hag, hM⟩
        exact ⟨c', im', hsc, hag,
          hR0 c' im' hM (imemMatchesImage_of_agreeOutside cid hinv.2 (him ▸ hag))⟩
      | readClk =>
        intro env
        rcases hio env with ⟨c', hsc, hM⟩
        exact ⟨c', hsc, hR0 c' (sh.imems.get cid) hM (him ▸ hinv.2)⟩
      | fifoPush fid val =>
        refine ⟨hio.1, fun hw env => ?_⟩
        rcases hio.2 hw env with ⟨c', hsc, hM⟩
        exact ⟨c', hsc, hR0 c' (sh.imems.get cid) hM (him ▸ hinv.2)⟩
      | fifoPushAny fid =>
        refine ⟨hio.1, fun hw env => ?_⟩
        rcases hio.2 hw env with ⟨c', val, hsc, hM⟩
        exact ⟨c', val, hsc, hR0 c' (sh.imems.get cid) hM (him ▸ hinv.2)⟩
      | fifoPop fid val =>
        refine ⟨hio.1, fun rest hent env => ?_⟩
        rcases hio.2 rest hent env with ⟨c', hsc, hM⟩
        exact ⟨c', hsc, hR0 c' (sh.imems.get cid) hM (him ▸ hinv.2)⟩
      | evSet mask =>
        intro env
        rcases hio env with ⟨c', hsc, hM⟩
        exact ⟨c', hsc, hR0 c' (sh.imems.get cid) hM (him ▸ hinv.2)⟩
      | evClr mask =>
        intro env
        rcases hio env with ⟨c', hsc, hM⟩
        exact ⟨c', hsc, hR0 c' (sh.imems.get cid) hM (him ▸ hinv.2)⟩
      | evWait mask =>
        refine ⟨hio.1, fun hnz env => ?_⟩
        rcases hio.2 hnz env with ⟨c', hsc, hM⟩
        exact ⟨c', hsc, hR0 c' (sh.imems.get cid) hM (him ▸ hinv.2)⟩
      | halt =>
        intro env
        rcases hio env with ⟨hsc, hM⟩
        exact ⟨hsc, hR0 _ (sh.imems.get cid) hM (him ▸ hinv.2)⟩
    | succ k' =>
      exact hRStep k' (Nat.lt_of_succ_lt_succ hk) c im sh hinv him

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
