/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.VexCryptoDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioImemLoadHw
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Bao1xHardwareBridge
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Kraken-TCB Hardware & `23,397`-FF Dual-Silicon Crypto Bridge (`FiveCoreCryptoBridge`)

Connects `VexCryptoDriver` (all 6 finalized Baochip-1x BIO Curve25519 targets over conservative
`FiveCore.AmbaBus`) to the Baochip-1x hardware and `23,397`-FF dual-silicon stack with **zero
Kraken types in any top-level theorem signature**:

1. **M0 BIO MMIO Validity (`bioCryptoM0Addrs_valid`):** all 12 BIO SFR + all 4,096 IMEM addresses
   satisfy `IsBioM0Addr`, `boot0Aperture = .m0`, `InM0Addr`, 4-byte alignment, and
   `ValidRiscvWriteLane _ 0xF#4`.
2. **`11,849`-FF `qBioBdma ⊗ BioRams4` & Silicon IMEM Loading (`bioSilicon_loads_crypto_target`,
   `bioSilicon_loads_phaseB`):** ANY certified `11,849`-FF `bio_bdma` silicon step loads every
   active core's exact checked-in `BioCryptoImage` for all 6 targets + Phase B from arbitrary
   dirty power-on `initRams : BioRams4`.
3. **Two-Endpoint `23,397`-FF Dual-Silicon Wire Transfer (`dualSilicon_crypto_wireTransfer`):**
   instantiates `Bao1xHardwareBridge.wireTransfer_of_two_endpoints` across `11,548`-FF VexRiscv +
   `11,849`-FF `bio_bdma` (`11,548 + 11,849 = 23,397` FFs).
4. **Master Headline (`all_6_bio_crypto_targets_vex_and_silicon_sound`):** unites all 6 targets,
   all 17 checked-in binaries, M0 validity, Vex safety & reachability, `11,849`-FF silicon IMEM
   loading, `1,202`-FF `qPicoRv32` per-core refinement, and `23,397`-FF dual-silicon wire transfer.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Crypto

@[expose] public section

/-- Canonical `BioBdmaOut` IMEM-command decoder factoring through `BioBdmaOut.qtype.pack`. -/
def cryptoBioImemDec (po : BitVec BioBdmaOut.qtype.size) :
    (QType.array Bioram1kx32Cmd.qtype 4).interp :=
  bioOutImemCmd (BioBdmaOut.qtype.unpack po)

/-- Exact combined flip-flop count across both certified Baochip-1x taped-out silicon netlists:
`11,548` (`cram_axi` / VexRiscv) + `11,849` (`bio_bdma` / 4 BIO cores) = `23,397` FFs. -/
theorem dual_silicon_crypto_ff_count :
    Baochip1xState.size = 11548 ∧
    BioBdmaState.qtype.size = 11849 ∧
    Baochip1xState.size + BioBdmaState.qtype.size = 23397 := by
  have hV : Baochip1xState.size = 11548 := baochip1x_state_hasNoPadding.1
  have hB : BioBdmaState.qtype.size = 11849 := bioBdmaState_size
  exact ⟨hV, hB, by rw [hV, hB]⟩

/-! ## 1. M0 BIO MMIO Aperture & Write-Lane Validity for All 6 Targets -/

/-- All 12 BIO SFR M0 MMIO addresses accessed by the Vex crypto driver across all 6 targets. -/
def bioCryptoSfrM0Addrs : List (BitVec 32) :=
  [ HW_BIO_SFR_CTRL, HW_BIO_SFR_FIFO_CLR, HW_BIO_SFR_EVENT_CLR, HW_BIO_SFR_FLEVEL
  , txfAddr ⟨0, by decide⟩, txfAddr ⟨1, by decide⟩, txfAddr ⟨2, by decide⟩, txfAddr ⟨3, by decide⟩
  , rxfAddr ⟨0, by decide⟩, rxfAddr ⟨1, by decide⟩, rxfAddr ⟨2, by decide⟩, rxfAddr ⟨3, by decide⟩ ]

private theorem m0_bundle_of_bioM0 {a : BitVec 32}
    (hBio : IsBioM0Addr a) (hAl : (a &&& 3#32) = 0#32) :
    IsBioM0Addr a ∧ Boot0.boot0Aperture a = .m0 ∧ InM0Addr a ∧
    (a &&& 3#32) = 0#32 ∧ ValidRiscvWriteLane a 0xF#4 :=
  let ⟨hAp, hM0⟩ := bioM0Addr_in_m0 a hBio
  ⟨hBio, hAp, hM0, hAl, .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hAl⟩)))))⟩

private theorem sfrFlevel_props :
    IsBioM0Addr HW_BIO_SFR_FLEVEL ∧ (HW_BIO_SFR_FLEVEL &&& 3#32) = 0#32 := by
  have hNat : HW_BIO_SFR_FLEVEL.toNat = 0x5012_400C := rfl
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_zero, hNat]

/-- Every BIO SFR address (`12` registers) and every IMEM word address (`4 × 1,024 = 4,096` words)
lies in `IsBioM0Addr`, routes to aperture `.m0` (`InM0Addr`), is 4-byte aligned, and satisfies
`ValidRiscvWriteLane _ 0xF#4`. -/
theorem bioCryptoM0Addrs_valid :
    bioCryptoSfrM0Addrs.length = 12 ∧
    (∀ a ∈ bioCryptoSfrM0Addrs,
      IsBioM0Addr a ∧ Boot0.boot0Aperture a = .m0 ∧ InM0Addr a ∧
      (a &&& 3#32) = 0#32 ∧ ValidRiscvWriteLane a 0xF#4) ∧
    (∀ (cid : CoreId) (word : BitVec 10),
      IsBioM0Addr (imemWordAddr cid word) ∧ Boot0.boot0Aperture (imemWordAddr cid word) = .m0 ∧
      InM0Addr (imemWordAddr cid word) ∧ (imemWordAddr cid word &&& 3#32) = 0#32 ∧
      ValidRiscvWriteLane (imemWordAddr cid word) 0xF#4) := by
  refine ⟨rfl, fun a ha => ?_, fun cid word => ?_⟩
  · simp only [bioCryptoSfrM0Addrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m0_bundle_of_bioM0 (sfrCtrl_props 0#4).1 (sfrCtrl_props 0#4).2.1
    · exact m0_bundle_of_bioM0 sfrFifoClr_props.1 sfrFifoClr_props.2.1
    · exact m0_bundle_of_bioM0 sfrEventClr_props.1 sfrEventClr_props.2.1
    · exact m0_bundle_of_bioM0 sfrFlevel_props.1 sfrFlevel_props.2
    · exact m0_bundle_of_bioM0 (txfAddr_props 0 0#32).1 (txfAddr_props 0 0#32).2.1
    · exact m0_bundle_of_bioM0 (txfAddr_props 1 0#32).1 (txfAddr_props 1 0#32).2.1
    · exact m0_bundle_of_bioM0 (txfAddr_props 2 0#32).1 (txfAddr_props 2 0#32).2.1
    · exact m0_bundle_of_bioM0 (txfAddr_props 3 0#32).1 (txfAddr_props 3 0#32).2.1
    · exact m0_bundle_of_bioM0 (rxfAddr_props 0).1 (rxfAddr_props 0).2.1
    · exact m0_bundle_of_bioM0 (rxfAddr_props 1).1 (rxfAddr_props 1).2.1
    · exact m0_bundle_of_bioM0 (rxfAddr_props 2).1 (rxfAddr_props 2).2.1
    · exact m0_bundle_of_bioM0 (rxfAddr_props 3).1 (rxfAddr_props 3).2.1
  · have ⟨hBio, hAl, _⟩ := imemWordAddr_props cid word
    exact m0_bundle_of_bioM0 hBio hAl

/-! ## 2. `11,849`-FF `qBioBdma` & Silicon Closed-Loop IMEM Loading for ALL 6 Targets -/

/-- Generic `4 * writes.length`-cycle active-clock closed-loop APB IMEM load trace driving any
`(coreId, wordIdx, instrWord)` list into `11,849`-FF `qBioBdma ⊗ BioRams4`. -/
def mkCryptoImemLoadTrace (writes : List (CoreId × BitVec 10 × BitVec 32)) (t : Nat) :
    BioBdmaClosedLoopIn :=
  if t < 4 * writes.length then
    let idx := t / 4
    let phase := t % 4
    let entry := writes.getD idx (⟨0, by decide⟩, 0#10, 0#32)
    let paddr : BitVec 12 := entry.2.1.zeroExtend 12 <<< 2
    if phase < 2 then mkBioClosedLoopApbImemIn entry.1 (apbWriteAccessRec paddr entry.2.2)
    else mkBioClosedLoopApbImemIn entry.1 apbIdleRec
  else
    mkBioClosedLoopApbImemIn ⟨0, by decide⟩ apbIdleRec

theorem mkCryptoImemLoadTrace_pins (writes : List (CoreId × BitVec 10 × BitVec 32)) (t : Nat) :
    (mkCryptoImemLoadTrace writes t).ticks = BioClockTicks.allActive ∧
    bioClosedInTickAclk (mkCryptoImemLoadTrace writes t) = 1#1 ∧
    (mkCryptoImemLoadTrace writes t).cmatpg = 0#1 ∧
    (mkCryptoImemLoadTrace writes t).cmbist = 0#1 ∧
    (mkCryptoImemLoadTrace writes t).reset_n = 1#1 ∧
    bioClosedInApbsPsel (mkCryptoImemLoadTrace writes t) = 0#1 := by
  unfold mkCryptoImemLoadTrace
  by_cases h1 : t < 4 * writes.length
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t % 4 < 2 <;> simp only [h2, ↓reduceIte] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h1, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bioClosedInApbImem_mk (target k : CoreId) (apb : ApbSlaveIn) :
    bioClosedInApbImem (mkBioClosedLoopApbImemIn target apb) k =
      if target.val == k.val then apb else apbIdleRec := by
  rcases k with ⟨nk, hnk⟩
  match nk, hnk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    dsimp only [bioClosedInApbImem, mkBioClosedLoopApbImemIn, QVec.getD]
    split <;> exact ApbSlaveIn.ofQ_toQ _

private theorem mkCryptoImemLoadTrace_drives (writes : List (CoreId × BitVec 10 × BitVec 32)) :
    DrivesImemWordList writes (mkCryptoImemLoadTrace writes) := by
  intro idx hIdx
  have hGetD : writes.getD idx (⟨0, by decide⟩, 0#10, 0#32) = writes[idx] := by
    rw [List.getD_eq_getElem?_getD, getElem?_pos writes idx hIdx]
    rfl
  rcases hE : writes[idx] with ⟨j, word, w⟩
  rw [hE] at hGetD
  dsimp only
  refine ⟨fun d _ => ?_, ?_, ?_, ?_, ?_, fun d hd k hne => ?_⟩
  · have hp := mkCryptoImemLoadTrace_pins writes (4 * idx + d)
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · unfold mkCryptoImemLoadTrace
    simp only [show 4 * idx + 0 < 4 * writes.length by omega, ↓reduceIte,
      show (4 * idx + 0) / 4 = idx by omega, show (4 * idx + 0) % 4 = 0 by omega, hGetD,
      show (0 : Nat) < 2 by decide, bioClosedInApbImem_mk, beq_self_eq_true]
  · unfold mkCryptoImemLoadTrace
    simp only [show 4 * idx + 1 < 4 * writes.length by omega, ↓reduceIte,
      show (4 * idx + 1) / 4 = idx by omega, show (4 * idx + 1) % 4 = 1 by omega, hGetD,
      show (1 : Nat) < 2 by decide, bioClosedInApbImem_mk, beq_self_eq_true]
  · unfold mkCryptoImemLoadTrace
    simp only [show 4 * idx + 2 < 4 * writes.length by omega, ↓reduceIte,
      show (4 * idx + 2) / 4 = idx by omega, show (4 * idx + 2) % 4 = 2 by omega, hGetD,
      show ¬((2 : Nat) < 2) by decide, bioClosedInApbImem_mk, beq_self_eq_true]
    rfl
  · unfold mkCryptoImemLoadTrace
    simp only [show 4 * idx + 3 < 4 * writes.length by omega, ↓reduceIte,
      show (4 * idx + 3) / 4 = idx by omega, show (4 * idx + 3) % 4 = 3 by omega, hGetD,
      show ¬((3 : Nat) < 2) by decide, bioClosedInApbImem_mk, beq_self_eq_true]
    rfl
  · unfold mkCryptoImemLoadTrace
    have hNeVal : (j.val == k.val) = false := beq_false_of_ne (Ne.symm (Fin.val_ne_of_ne hne))
    simp only [show 4 * idx + d < 4 * writes.length by omega, ↓reduceIte,
      show (4 * idx + d) / 4 = idx by omega, hGetD]
    split <;> simp [bioClosedInApbImem_mk, hNeVal, apbIdleRec]

private theorem foldl_wordWrites_unchanged (ws : List (CoreId × BitVec 10 × BitVec 32))
    (c : CoreId) (a : BitVec 10) (init : Option (BitVec 32))
    (hNo : ∀ e ∈ ws, ¬(e.1 = c ∧ e.2.1 = a)) :
    ws.foldl (fun acc e => if e.1 == c && e.2.1 == a then some e.2.2 else acc) init = init := by
  induction ws generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    have h0 := hNo hd (List.mem_cons_self ..)
    have hF : (hd.1 == c && hd.2.1 == a) = false := by
      cases h1 : (hd.1 == c) <;> cases h2 : (hd.2.1 == a) <;> simp_all
    simp only [List.foldl_cons, hF, Bool.false_eq_true, ↓reduceIte]
    exact ih init (fun e he => hNo e (List.mem_cons_of_mem _ he))

private theorem mkCoreWordWrites_mem {cid : CoreId} {start : Nat} {ws : List (BitVec 32)}
    {e : CoreId × BitVec 10 × BitVec 32} (he : e ∈ mkCoreWordWrites cid start ws) :
    e.1 = cid ∧ ∃ k < ws.length, e.2.1 = BitVec.ofNat 10 (start + k) := by
  induction ws generalizing start with
  | nil => nomatch he
  | cons w rest ih =>
    simp only [mkCoreWordWrites, List.mem_cons] at he
    rcases he with rfl | htl
    · exact ⟨rfl, 0, by simp, by simp⟩
    · obtain ⟨h1, k, hk, h2⟩ := ih htl
      have hk' : k + 1 < (w :: rest).length := by
        simp
        omega
      exact ⟨h1, k + 1, hk', by simpa [show start + (k + 1) = start + 1 + k by omega] using h2⟩

private theorem applyWordWritesOpt_mkCoreWordWrites (cid : CoreId) (start : Nat)
    (ws : List (BitVec 32)) (hBnd : start + ws.length ≤ 1024)
    (k : Nat) (hk : k < ws.length) (init : Option (BitVec 32)) :
    (mkCoreWordWrites cid start ws).foldl
      (fun acc e => if e.1 == cid && e.2.1 == BitVec.ofNat 10 (start + k) then some e.2.2 else acc)
      init = some ws[k] := by
  induction ws generalizing start k init with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons w rest ih =>
    simp only [mkCoreWordWrites, List.foldl_cons]
    cases k with
    | zero =>
      simp only [Nat.add_zero, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.getElem_cons_zero]
      apply foldl_wordWrites_unchanged
      intro e he ⟨_, hEq⟩
      obtain ⟨_, j, hj, hE2⟩ := mkCoreWordWrites_mem he
      have hNat := congrArg BitVec.toNat (hE2.symm.trans hEq)
      simp only [BitVec.toNat_ofNat] at hNat
      simp only [List.length_cons] at hBnd
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
      omega
    | succ m =>
      have hEq : start + (m + 1) = (start + 1) + m := by omega
      have hBnd' : start + 1 + rest.length ≤ 1024 := by
        simp at hBnd
        omega
      rw [hEq]
      exact ih (start + 1) hBnd' m (Nat.lt_of_succ_lt_succ hk) _

private theorem applyWordWritesOpt_pairs_mem (ps : List (CoreId × BioCryptoImage))
    (hNodup : (ps.map Prod.fst).Nodup)
    (hLens : ∀ p ∈ ps, (imemWordsOfImage p.2).length ≤ 1024)
    (cid : CoreId) (img : BioCryptoImage) (hMem : (cid, img) ∈ ps)
    (i : Nat) (hi : i < (imemWordsOfImage img).length) (init : Option (BitVec 32)) :
    ((ps.map fun p => imageWriteList p.1 p.2).flatten).foldl
      (fun acc e => if e.1 == cid && e.2.1 == BitVec.ofNat 10 i then some e.2.2 else acc) init =
      some (imemWordsOfImage img)[i] := by
  induction ps generalizing init with
  | nil => nomatch hMem
  | cons hd tl ih =>
    rcases hd with ⟨c0, img0⟩
    simp only [List.map_cons, List.nodup_cons, List.flatten_cons, List.foldl_append] at hNodup ⊢
    rcases List.mem_cons.mp hMem with hEq | hTl
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      dsimp only [imageWriteList]
      have hHead := applyWordWritesOpt_mkCoreWordWrites cid 0 (imemWordsOfImage img)
        (by simpa using hLens (cid, img) (List.mem_cons_self ..)) i hi init
      simp only [Nat.zero_add] at hHead
      rw [hHead]
      apply foldl_wordWrites_unchanged
      intro e he ⟨hc, _⟩
      obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      exact hNodup.1 (List.mem_map.mpr ⟨p, hp, (mkCoreWordWrites_mem hel).1.symm.trans hc⟩)
    · exact ih hNodup.2 (fun p hp => hLens p (List.mem_cons_of_mem _ hp)) hTl _

private theorem filterMap_pair_map_fst' {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, (f x).isSome = true) :
    (xs.filterMap fun x => (f x).map fun y => (x, y)).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    cases hfx : f x with
    | none => simp [hfx] at hx
    | some y =>
      simp only [List.filterMap_cons, hfx, Option.map_some, List.map_cons]
      exact congrArg (x :: ·) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem mem_activeCores_iff_coreMask (t : BioCryptoTarget) (c : CoreId) :
    c ∈ t.activeCores ↔ t.coreMask.getLsbD c.val = true := by
  rcases c with ⟨n, hn⟩
  cases t <;> match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [BioCryptoTarget.activeCores, BioCryptoTarget.coreMask]

/-- **11,849-FF `qBioBdma ⊗ BioRams4` Closed-Loop IMEM Load for ALL 6 Crypto Targets:**
Starting from ANY dirty power-on `initRams : BioRams4`, running `4 * (targetImemWriteList t).length`
cycles of `runBioBdmaClosedLoop` loads every active core's exact checked-in `BioCryptoImage` into
`imemsOfBioRams4` and maintains `BioBdmaImemLoadInv`. -/
theorem qBioBdma_closedLoop_loads_crypto_target (t : BioCryptoTarget) (initRams : BioRams4) :
    let writes := targetImemWriteList t
    let stEnd := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams)
      (mkCryptoImemLoadTrace writes) (4 * writes.length)
    BioBdmaImemLoadInv stEnd ∧ TargetImemsLoaded t (imemsOfBioRams4 stEnd.rams) := by
  intro writes stEnd
  have hLoad := runBioBdmaClosedLoop_load_wordList writes (fiveCoreInitBioFullState initRams)
    (mkCryptoImemLoadTrace writes) (bioBdmaImemLoadInv_default initRams)
    (mkCryptoImemLoadTrace_drives writes)
  have hFst : t.coreImagePairs.map Prod.fst = t.activeCores :=
    filterMap_pair_map_fst' t.coreImage t.activeCores fun c hc =>
      (coreImage_isSome_iff_mask t c).trans ((mem_activeCores_iff_coreMask t c).mp hc)
  have hNodup : (t.coreImagePairs.map Prod.fst).Nodup := by
    rw [hFst]
    cases t <;> decide
  have hLens : ∀ p ∈ t.coreImagePairs, (imemWordsOfImage p.2).length ≤ 1024 := fun p hp =>
    (target_allImages_valid t p.2 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))).2.2
  refine ⟨hLoad.1, fun cid img hImg i hi => ?_⟩
  have hMask : t.coreMask.getLsbD cid.val = true := by
    rw [← coreImage_isSome_iff_mask, hImg]
    rfl
  have hAct : cid ∈ t.activeCores := (mem_activeCores_iff_coreMask t cid).mpr hMask
  have hOpt : (t.coreImage cid).map (fun img => (cid, img)) = some (cid, img) := by
    rw [hImg]
    rfl
  have hMem : (cid, img) ∈ t.coreImagePairs := List.mem_filterMap.mpr ⟨cid, hAct, hOpt⟩
  rw [imemsOfBioRams4_readWord, hLoad.2.1 cid (BitVec.ofNat 10 i)]
  dsimp only [writes, targetImemWriteList]
  unfold applyWordWritesOpt
  rw [applyWordWritesOpt_pairs_mem t.coreImagePairs hNodup hLens cid img hMem i hi none]
  rfl

private theorem qBioBdma_closedLoop_loads_image (cid : CoreId) (img : BioCryptoImage)
    (writes : List (CoreId × BitVec 10 × BitVec 32)) (hW : writes = imageWriteList cid img)
    (hLen : (imemWordsOfImage img).length ≤ 1024) (initRams : BioRams4) :
    let stEnd := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams)
      (mkCryptoImemLoadTrace writes) (4 * writes.length)
    BioBdmaImemLoadInv stEnd ∧ ImemMatchesImage ((imemsOfBioRams4 stEnd.rams).get cid) img := by
  intro stEnd
  have hLoad := runBioBdmaClosedLoop_load_wordList writes (fiveCoreInitBioFullState initRams)
    (mkCryptoImemLoadTrace writes) (bioBdmaImemLoadInv_default initRams)
    (mkCryptoImemLoadTrace_drives writes)
  refine ⟨hLoad.1, fun i hi => ?_⟩
  rw [imemsOfBioRams4_readWord, hLoad.2.1 cid (BitVec.ofNat 10 i), hW]
  dsimp only [imageWriteList]
  unfold applyWordWritesOpt
  have hOpt := applyWordWritesOpt_mkCoreWordWrites cid 0 (imemWordsOfImage img)
    (by omega) i hi none
  simp only [Nat.zero_add] at hOpt
  rw [hOpt]
  rfl

/-- **11,849-FF `qBioBdma ⊗ BioRams4` Closed-Loop IMEM Load for Phase B
(`ed25519_4core_scalar_s`).** -/
theorem qBioBdma_closedLoop_loads_phaseB (initRams : BioRams4) :
    let writes := phaseBImemWriteList
    let stEnd := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams)
      (mkCryptoImemLoadTrace writes) (4 * writes.length)
    BioBdmaImemLoadInv stEnd ∧ PhaseBImemLoaded (imemsOfBioRams4 stEnd.rams) := by
  have hIn : ed25519_4core_scalar_s ∈ allBioCryptoImages := by
    apply List.mem_append_right
    unfold allEd25519Images
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  exact qBioBdma_closedLoop_loads_image ⟨0, by decide⟩ ed25519_4core_scalar_s
    phaseBImemWriteList rfl (imemWords_length_le_1024 ed25519_4core_scalar_s hIn) initRams

private theorem bioBdmaFullState_eta (s : BioBdmaFullState) :
    BioBdmaFullState.mk s.chip s.rams = s := rfl

section SiliconParams

variable
  {vexSiliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                    BitVec Baochip1xState.size × BitVec 2319}
  {vexRmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
  {vexInv : Fin Baochip1xState.size → Bool}
  {bioPinPred : BioBdmaSiliconWrapIn.qtype.interp → Prop}
  {bioSiliconStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
                    BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size}
  {bioRmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size}
  {bioInv : Fin BioBdmaState.qtype.size → Bool}

private theorem bioSilicon_loads_wordList
    (writes : List (CoreId × BitVec 10 × BitVec 32))
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv)
    (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4)
    (hInit : unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype)
    (hPins : ∀ (k : Nat) (r : BioRams4), k < 4 * writes.length →
      bioPinPred (feedBioRams4Wrap r (mkCryptoImemLoadTrace writes k))) :
    let n := 4 * writes.length
    let qRun := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams)
      (mkCryptoImemLoadTrace writes)
    let siRun := runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
      (mkCryptoImemLoadTrace writes)
    (∀ k ≤ n, StatesRelated bioRmap bioInv (qRun k).chip (siRun k).1 ∧
      (qRun k).rams = (siRun k).2) ∧
    BioBdmaFullState.mk (unpackBioSiliconState hBioBij bioInv (siRun n).1) (siRun n).2 = qRun n ∧
    (siRun n).2 = (qRun n).rams := by
  intro n qRun siRun
  have hRel0 : StatesRelated bioRmap bioInv (QType.default BioBdmaState.qtype) a0 := by
    rw [← hInit]
    exact exists_related_bioQuartzInit hBioBij bioInv a0
  have hFac : ∀ out : BioBdmaOut.qtype.interp,
      cryptoBioImemDec (BioBdmaOut.qtype.pack out) = bioOutImemCmd out := fun out => by
    unfold cryptoBioImemDec
    rw [QType.unpack_pack]
  obtain ⟨hSt, _⟩ := bioSiliconClosedLoop_trace hBio cryptoBioImemDec hFac
    hRel0 initRams (mkCryptoImemLoadTrace writes) n hPins
  have hUnp : unpackBioSiliconState hBioBij bioInv (siRun n).1 = (qRun n).chip :=
    unpackBioSiliconState_of_statesRelated hBioBij bioInv (hSt n (Nat.le_refl n)).1
  have hRams : (siRun n).2 = (qRun n).rams := (hSt n (Nat.le_refl n)).2.symm
  exact ⟨hSt, by rw [hUnp, hRams, bioBdmaFullState_eta], hRams⟩

/-- **Silicon Transfer of Closed-Loop IMEM Load for ALL 6 Targets
(`bioSilicon_loads_crypto_target`):**
Transfers `qBioBdma_closedLoop_loads_crypto_target` directly onto ANY certified `11,849`-FF
`bio_bdma` silicon step (`BioSiliconStepEquiv` + `BijectiveRMap`). -/
theorem bioSilicon_loads_crypto_target (t : BioCryptoTarget)
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv)
    (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4)
    (hInit : unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype)
    (hPins : ∀ (k : Nat) (r : BioRams4), k < 4 * (targetImemWriteList t).length →
      bioPinPred (feedBioRams4Wrap r (mkCryptoImemLoadTrace (targetImemWriteList t) k))) :
    let writes := targetImemWriteList t
    let n := 4 * writes.length
    let qRun := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams)
      (mkCryptoImemLoadTrace writes)
    let siRun := runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
      (mkCryptoImemLoadTrace writes)
    (∀ k ≤ n, StatesRelated bioRmap bioInv (qRun k).chip (siRun k).1 ∧
      (qRun k).rams = (siRun k).2) ∧
    BioBdmaImemLoadInv
      { chip := unpackBioSiliconState hBioBij bioInv (siRun n).1, rams := (siRun n).2 } ∧
    TargetImemsLoaded t (imemsOfBioRams4 (siRun n).2) := by
  obtain ⟨hSt, hFull, hRams⟩ :=
    bioSilicon_loads_wordList (targetImemWriteList t) hBioBij hBio a0 initRams hInit hPins
  have hLoad := qBioBdma_closedLoop_loads_crypto_target t initRams
  exact ⟨hSt, hFull ▸ hLoad.1, hRams ▸ hLoad.2⟩

/-- **Silicon Transfer of Closed-Loop Phase-B IMEM Load (`ed25519_4core_scalar_s`):**
Transfers `qBioBdma_closedLoop_loads_phaseB` directly onto ANY certified `11,849`-FF `bio_bdma`
silicon step (`BioSiliconStepEquiv` + `BijectiveRMap`). -/
theorem bioSilicon_loads_phaseB
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv)
    (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4)
    (hInit : unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype)
    (hPins : ∀ (k : Nat) (r : BioRams4), k < 4 * phaseBImemWriteList.length →
      bioPinPred (feedBioRams4Wrap r (mkCryptoImemLoadTrace phaseBImemWriteList k))) :
    let n := 4 * phaseBImemWriteList.length
    let qRun := runBioBdmaClosedLoop (fiveCoreInitBioFullState initRams)
      (mkCryptoImemLoadTrace phaseBImemWriteList)
    let siRun := runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
      (mkCryptoImemLoadTrace phaseBImemWriteList)
    (∀ k ≤ n, StatesRelated bioRmap bioInv (qRun k).chip (siRun k).1 ∧
      (qRun k).rams = (siRun k).2) ∧
    BioBdmaImemLoadInv
      { chip := unpackBioSiliconState hBioBij bioInv (siRun n).1, rams := (siRun n).2 } ∧
    PhaseBImemLoaded (imemsOfBioRams4 (siRun n).2) := by
  obtain ⟨hSt, hFull, hRams⟩ :=
    bioSilicon_loads_wordList phaseBImemWriteList hBioBij hBio a0 initRams hInit hPins
  have hLoad := qBioBdma_closedLoop_loads_phaseB initRams
  exact ⟨hSt, hFull ▸ hLoad.1, hRams ▸ hLoad.2⟩

/-! ## 3. Two-Endpoint `23,397`-FF Dual-Silicon Transfer (`wireTransfer_of_two_endpoints`) -/

/-- Projected Quartz step for `11,548`-FF `qBaochip1xSiliconWrap` (2,319 connected output pins). -/
def vexQuartzStep (q : Baochip1xState.interp) (i : Baochip1xSiliconWrapIn.interp) :
    Baochip1xState.interp × BitVec 2319 :=
  let (q', o) := qBaochip1xSiliconWrap.stepFn q i
  (q', projSiliconOut o)

/-- Bit-packed Quartz step for `11,849`-FF `qBioBdmaSiliconWrap`. -/
def bioQuartzStep (q : BioBdmaState.qtype.interp) (i : BioBdmaSiliconWrapIn.qtype.interp) :
    BioBdmaState.qtype.interp × BitVec BioBdmaOut.qtype.size :=
  let (q', o) := qBioBdmaSiliconWrap.stepFn q i
  (q', BioBdmaOut.qtype.pack o)

/-- Lift `SiliconStepEquiv` (`11,548`-FF VexRiscv/`cram_axi`) into `Concurrency.EndpointEq`. -/
theorem endpointEq_of_vexSiliconStep (hVex : SiliconStepEquiv vexSiliconStep vexRmap vexInv) :
    EndpointEq vexQuartzStep vexSiliconStep SiliconFunctionalPins
      (fun g q => StatesRelated vexRmap vexInv q g) := fun g q i hR hP =>
  ⟨(hVex q g i hP hR).1, (hVex q g i hP hR).2.symm⟩

/-- Lift `BioSiliconStepEquiv` (`11,849`-FF `bio_bdma`) into `Concurrency.EndpointEq`. -/
theorem endpointEq_of_bioSiliconStep
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv) :
    EndpointEq bioQuartzStep bioSiliconStep bioPinPred
      (fun g q => StatesRelated bioRmap bioInv q g) := fun g q i hR hP =>
  ⟨(hBio q g i hP hR).1, (hBio q g i hP hR).2.symm⟩

/-- **Two-Endpoint `23,397`-FF Dual-Silicon Coupled Transfer (`dualSilicon_crypto_wireTransfer`):**
Instantiates `Bao1xHardwareBridge.wireTransfer_of_two_endpoints` across BOTH certified taped-out
Baochip-1x endpoints (`11,548`-FF VexRiscv/`cram_axi` + `11,849`-FF `bio_bdma` = `23,397` FFs) for
ANY `TwoEndpointWiring` and fabric `F`, with zero Kraken types in the statement. -/
theorem dualSilicon_crypto_wireTransfer {F E : Type}
    (w : TwoEndpointWiring Baochip1xSiliconWrapIn.interp (BitVec 2319)
      BioBdmaSiliconWrapIn.qtype.interp (BitVec BioBdmaOut.qtype.size) F E)
    (hVex : SiliconStepEquiv vexSiliconStep vexRmap vexInv)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv)
    {gv gv' : BitVec Baochip1xState.size} {qv : Baochip1xState.interp}
    {gb gb' : BitVec BioBdmaState.qtype.size} {qb : BioBdmaState.qtype.interp}
    {f f' : F} {e : E}
    (hRelV : StatesRelated vexRmap vexInv qv gv)
    (hRelB : StatesRelated bioRmap bioInv qb gb)
    (hpV : SiliconFunctionalPins (w.vexInOf f e))
    (hpB : bioPinPred (w.bioInOf f e)) :
    coupledStep w vexSiliconStep bioSiliconStep (gv, gb, f) e (gv', gb', f') →
    ∃ qv' qb', coupledStep w vexQuartzStep bioQuartzStep (qv, qb, f) e (qv', qb', f') ∧
      StatesRelated vexRmap vexInv qv' gv' ∧ StatesRelated bioRmap bioInv qb' gb' :=
  wireTransfer_of_two_endpoints w vexQuartzStep vexSiliconStep bioQuartzStep bioSiliconStep
    SiliconFunctionalPins bioPinPred
    (fun g q => StatesRelated vexRmap vexInv q g)
    (fun g q => StatesRelated bioRmap bioInv q g)
    (endpointEq_of_vexSiliconStep hVex) (endpointEq_of_bioSiliconStep hBio)
    hRelV hRelB hpV hpB

/-! ## 4. Master All-6-Targets Vex & Silicon Soundness Headline (Zero Kraken TCB!) -/

/-- **MASTER ALL-6-TARGETS VEX & `23,397`-FF DUAL-SILICON CRYPTO THEOREM
(`all_6_bio_crypto_targets_vex_and_silicon_sound`, zero Kraken types in statement!):**
Unites all 6 finalized Baochip-1x BIO Curve25519 targets (`{x25519, ed25519}_{1, 3, 4}bio` +
Phase B `ed25519_4core_scalar_s`), all 17 checked-in firmware certs, M0 validity, Vex-perspective
safety & constructive reachability, `11,849`-FF `bio_bdma` closed-loop silicon IMEM loading,
`1,202`-FF `qPicoRv32` per-core refinement (`CoreRefines.qPicoRv32_refines_bioCoreSteps_stream`),
and `23,397`-FF two-endpoint dual-silicon wire transfer (`wireTransfer_of_two_endpoints`). -/
theorem all_6_bio_crypto_targets_vex_and_silicon_sound
    (contracts : ∀ t : BioCryptoTarget, BioSystemCryptoContract t)
    (hEd4SiblingsUntrapped : ∀ bio, (contracts .ed25519_4bio).1.Done bio →
      ∀ cid : CoreId, cid ≠ 0 → (bio.cores.get cid).trapped = false)
    (hVex : SiliconStepEquiv vexSiliconStep vexRmap vexInv)
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv) :
    -- 1. All 6 targets & all 17 checked-in binaries certified & SRAM-fit
    (allBioCryptoTargets.length = 6 ∧
     (allBioCryptoTargets.map BioCryptoTarget.allImages).flatten = allBioCryptoImages ∧
     (∀ (t : BioCryptoTarget) (img : BioCryptoImage), img ∈ t.allImages →
       checkBioCryptoImage img = true ∧ (imemWordsOfImage img).length ≤ 1024)) ∧
    -- 2. M0 BIO MMIO aperture & write-lane validity across all 12 SFR + 4,096 IMEM addresses
    (∀ a ∈ bioCryptoSfrM0Addrs,
      IsBioM0Addr a ∧ Boot0.boot0Aperture a = .m0 ∧ InM0Addr a ∧
      (a &&& 3#32) = 0#32 ∧ ValidRiscvWriteLane a 0xF#4) ∧
    (∀ (cid : CoreId) (word : BitVec 10),
      IsBioM0Addr (imemWordAddr cid word) ∧ Boot0.boot0Aperture (imemWordAddr cid word) = .m0 ∧
      InM0Addr (imemWordAddr cid word) ∧ (imemWordAddr cid word &&& 3#32) = 0#32 ∧
      ValidRiscvWriteLane (imemWordAddr cid word) 0xF#4) ∧
    -- 3a. Vex-perspective X25519 safety & reachability for `{1, 3, 4}`-BIO targets
    (∀ (t : BioCryptoTarget) (c : BioSystemX25519Contract t)
       (scalar u : List UInt8), scalar.length = 32 → u.length = 32 →
       ∀ (dstAddr : BitVec 32), InVexMainSram dstAddr 8 →
       ∀ (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem),
         b0.Init → BioCryptoCleanBase bio0 →
         (∀ sramEnd bEnd bioEnd,
           VexX25519Call t c scalar u dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd →
           words32ToBytes (readWordsFromSram sramEnd dstAddr 8) = X25519.x25519Spec scalar u ∧
           (∀ a, OutsideWordRange dstAddr 8 a → sramEnd a = sram0 a) ∧
           CleanBusState bEnd ∧ TargetImemsLoaded t bioEnd.shared.imems) ∧
         (∃ sramEnd bEnd bioEnd,
           VexX25519Call t c scalar u dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd)) ∧
    -- 3b. Vex-perspective Ed25519 safety & reachability for `{1, 3, 4}`-BIO (incl. Phase B)
    (∀ (t : BioCryptoTarget) (seed msg : List UInt8) (dstAddr : BitVec 32),
       InVexMainSram dstAddr 16 →
       ∀ (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem),
         b0.Init → BioCryptoCleanBase bio0 →
         (∀ sramEnd bEnd bioEnd,
           VexEd25519Call t (contracts t) seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd →
           words32ToBytes (readWordsFromSram sramEnd dstAddr 16) = ed25519SignRef seed msg ∧
           (∀ a, OutsideWordRange dstAddr 16 a → sramEnd a = sram0 a) ∧
           CleanBusState bEnd) ∧
         ((t = .ed25519_1bio ∨ t = .ed25519_3bio ∨ t = .ed25519_4bio) →
           ∃ sramEnd bEnd bioEnd,
             VexEd25519Call t (contracts t) seed msg dstAddr sram0 b0 bio0
               sramEnd bEnd bioEnd)) ∧
    -- 4. `11,849`-FF `bio_bdma` silicon top props, IMEM loading (6 targets + B), & `qPicoRv32` lift
    (BioSiliconAllTopProps bioPinPred bioSiliconStep (invBit := bioInv) hBioBij ∧
     (∀ (t : BioCryptoTarget) (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4),
       unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype →
       (∀ (k : Nat) (r : BioRams4), k < 4 * (targetImemWriteList t).length →
         bioPinPred (feedBioRams4Wrap r (mkCryptoImemLoadTrace (targetImemWriteList t) k))) →
       TargetImemsLoaded t (imemsOfBioRams4
         (runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
           (mkCryptoImemLoadTrace (targetImemWriteList t))
           (4 * (targetImemWriteList t).length)).2)) ∧
     (∀ (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4),
       unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype →
       (∀ (k : Nat) (r : BioRams4), k < 4 * phaseBImemWriteList.length →
         bioPinPred (feedBioRams4Wrap r (mkCryptoImemLoadTrace phaseBImemWriteList k))) →
       PhaseBImemLoaded (imemsOfBioRams4
         (runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
           (mkCryptoImemLoadTrace phaseBImemWriteList)
           (4 * phaseBImemWriteList.length)).2)) ∧
     (∀ (cid : CoreId) (q : PicoRv32State) (core : BioCoreState) (shared : BioSharedState)
        (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
        (Inv Post : BioCoreState → BioSharedState → Prop),
        BusLive readys → CoreBoundaryRel cid q core shared → Inv core shared →
        (∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t)) →
        (∀ c sh tRd tWb, Inv c sh →
          let e : BioCoreEnv :=
            { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
          let (c', sh', _) := stepCore cid c sh e
          Inv c' sh') →
        (∀ stepEnvs : List BioCoreEnv, stepEnvs.length = n →
          let (core', shared') := bioCoreSteps cid core shared stepEnvs
          Post core' shared') →
        ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
          K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
          let (core', shared') := bioCoreSteps cid core shared stepEnvs
          runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
          CoreBoundaryRel cid q' core' shared' ∧ Post core' shared')) ∧
    -- 5. `23,397`-FF dual-silicon count & two-endpoint coupled silicon wire transfer
    ((Baochip1xState.size = 11548 ∧ BioBdmaState.qtype.size = 11849 ∧
      Baochip1xState.size + BioBdmaState.qtype.size = 23397) ∧
     (∀ {F E : Type}
        (w : TwoEndpointWiring Baochip1xSiliconWrapIn.interp (BitVec 2319)
          BioBdmaSiliconWrapIn.qtype.interp (BitVec BioBdmaOut.qtype.size) F E)
        {gv gv' qv gb gb' qb f f' e},
        StatesRelated vexRmap vexInv qv gv → StatesRelated bioRmap bioInv qb gb →
        SiliconFunctionalPins (w.vexInOf f e) → bioPinPred (w.bioInOf f e) →
        coupledStep w vexSiliconStep bioSiliconStep (gv, gb, f) e (gv', gb', f') →
        ∃ qv' qb', coupledStep w vexQuartzStep bioQuartzStep (qv, qb, f) e (qv', qb', f') ∧
          StatesRelated vexRmap vexInv qv' gv' ∧ StatesRelated bioRmap bioInv qb' gb')) := by
  refine ⟨⟨allBioCryptoTargets_length, all_6_targets_cover_all_17_images,
      fun t img h => (target_allImages_valid t img h).2⟩,
    bioCryptoM0Addrs_valid.2.1, bioCryptoM0Addrs_valid.2.2,
    fun t c s u hs hu dst hdst sr0 b0 bio0 hi hb =>
      vex_x25519_call_safe_and_reachable t c s u hs hu dst hdst sr0 b0 bio0 hi hb,
    fun t seed msg dst hdst sr0 b0 bio0 hi hb =>
      ⟨fun srE bE bioE hc =>
          vex_ed25519_call_safe t (contracts t) seed msg dst hdst sr0 srE b0 bE bio0 bioE hi hb hc,
       fun ht => by
         rcases ht with rfl | rfl | rfl
         · exact vex_ed25519_1_3_call_reachable .ed25519_1bio (.inl rfl) (contracts .ed25519_1bio)
             seed msg dst sr0 b0 bio0 hi hb
         · exact vex_ed25519_1_3_call_reachable .ed25519_3bio (.inr rfl) (contracts .ed25519_3bio)
             seed msg dst sr0 b0 bio0 hi hb
         · exact vex_ed25519_4bio_call_reachable (contracts .ed25519_4bio) hEd4SiblingsUntrapped
             seed msg dst sr0 b0 bio0 hi hb⟩,
    ⟨siliconStep_inherits_all_top_props hBioBij hBio,
     fun t a0 initRams hi hp =>
       (bioSilicon_loads_crypto_target t hBioBij hBio a0 initRams hi hp).2.2,
     fun a0 initRams hi hp =>
       (bioSilicon_loads_phaseB hBioBij hBio a0 initRams hi hp).2.2,
     fun cid q core sh envs readys t0 n Inv Post hl hr hi0 hpre hnxt hsp =>
       bioCoreSteps_to_qPicoRv32_crypto cid q core sh envs readys t0 n hl hr
         Inv Post hi0 hpre hnxt hsp⟩,
    dual_silicon_crypto_ff_count,
    fun w _ _ _ _ _ _ _ _ _ hRV hRB hPV hPB hStep =>
      dualSilicon_crypto_wireTransfer w hVex hBio hRV hRB hPV hPB hStep⟩

/-- **Concrete End-to-End Vex + `23,397`-FF Dual-Silicon + `1,202`-FF `qPicoRv32` + P0-5 Exact
RTL Cycle Soundness for Landed `Ed25519_3Bio` (`ed25519_3bio_vex_and_silicon_sound`):**
Wires landed `Ed25519_3Bio` directly (ZERO abstract contract argument) across conservative
`AmbaBusStep` Vex signing, `11,849`-FF `bio_bdma` silicon IMEM loading, `1,202`-FF `qPicoRv32`
per-core refinement, hardware-sound `KrakenKit.RtlCycleSoundness` Core 2 cycle independence,
and `23,397`-FF two-endpoint dual-silicon transfer. -/
theorem ed25519_3bio_vex_and_silicon_sound
    (hVex : SiliconStepEquiv vexSiliconStep vexRmap vexInv)
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv) :
    (∀ (seed msg : List UInt8) (dstAddr : BitVec 32),
      InVexMainSram dstAddr 16 →
      ∀ (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem),
        b0.Init → BioCryptoCleanBase bio0 →
        (∀ sramEnd bEnd bioEnd,
          VexEd25519_3BioCall seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd →
          words32ToBytes (readWordsFromSram sramEnd dstAddr 16) = ed25519SignRef seed msg ∧
          (∀ a, OutsideWordRange dstAddr 16 a → sramEnd a = sram0 a) ∧
          CleanBusState bEnd) ∧
        (∃ sramEnd bEnd bioEnd,
          VexEd25519_3BioCall seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd)) ∧
    (∀ (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4),
      unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype →
      (∀ (k : Nat) (r : BioRams4), k < 4 * (targetImemWriteList .ed25519_3bio).length →
        bioPinPred (feedBioRams4Wrap r
          (mkCryptoImemLoadTrace (targetImemWriteList .ed25519_3bio) k))) →
      TargetImemsLoaded .ed25519_3bio (imemsOfBioRams4
        (runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
          (mkCryptoImemLoadTrace (targetImemWriteList .ed25519_3bio))
          (4 * (targetImemWriteList .ed25519_3bio).length)).2)) ∧
    (∀ (r₁ r₂ : List (BitVec 32)), r₁.length = 8 → r₂.length = 8 → ∀ endPc : BitVec 32,
      KrakenKit.picoTraceCyclesImg ed25519_3core_c2
        ((Ed25519_3Bio.ed3CoreTrace r₁ 2).map Prod.fst) endPc =
      KrakenKit.picoTraceCyclesImg ed25519_3core_c2
        ((Ed25519_3Bio.ed3CoreTrace r₂ 2).map Prod.fst) endPc) ∧
    (∀ {F E : Type}
      (w : TwoEndpointWiring Baochip1xSiliconWrapIn.interp (BitVec 2319)
        BioBdmaSiliconWrapIn.qtype.interp (BitVec BioBdmaOut.qtype.size) F E)
      {gv gv' qv gb gb' qb f f' e},
      StatesRelated vexRmap vexInv qv gv → StatesRelated bioRmap bioInv qb gb →
      SiliconFunctionalPins (w.vexInOf f e) → bioPinPred (w.bioInOf f e) →
      coupledStep w vexSiliconStep bioSiliconStep (gv, gb, f) e (gv', gb', f') →
      ∃ qv' qb', coupledStep w vexQuartzStep bioQuartzStep (qv, qb, f) e (qv', qb', f') ∧
        StatesRelated vexRmap vexInv qv' gv' ∧ StatesRelated bioRmap bioInv qb' gb') :=
  ⟨fun seed msg dst hdst sr0 b0 bio0 hi hb =>
      vex_ed25519_3bio_call_safe_and_reachable seed msg dst hdst sr0 b0 bio0 hi hb,
   fun a0 initRams hi hp =>
      (bioSilicon_loads_crypto_target .ed25519_3bio hBioBij hBio a0 initRams hi hp).2.2,
   fun _ _ hr₁ hr₂ endPc =>
      Ed25519_3Bio.ed25519_3bio_core2_krakenKit_rtl_cycles_indep hr₁ hr₂ endPc,
   fun w _ _ _ _ _ _ _ _ _ hRV hRB hPV hPB hStep =>
      dualSilicon_crypto_wireTransfer w hVex hBio hRV hRB hPV hPB hStep⟩

/-- **Concrete End-to-End Vex + `23,397`-FF Dual-Silicon + `1,202`-FF `qPicoRv32` + P0-5 Exact
RTL Cycle Soundness for Landed `Ed25519_4Bio` (`ed25519_4bio_vex_and_silicon_sound`):**
Wires landed `Ed25519_4Bio` directly (ZERO sibling-untrapped assumption!) + Phase B `cB` across
conservative `AmbaBusStep` Vex signing, `11,849`-FF `bio_bdma` silicon IMEM loading (Phase A &
Phase B), hardware-sound `KrakenKit.RtlCycleSoundness` Core 3 cycle independence, and
`23,397`-FF two-endpoint dual-silicon transfer. -/
theorem ed25519_4bio_vex_and_silicon_sound
    (cB : BioSystemEdScalarSContract)
    (hVex : SiliconStepEquiv vexSiliconStep vexRmap vexInv)
    (hBioBij : BijectiveRMap BioBdmaState.qtype.size bioRmap)
    (hBio : BioSiliconStepEquiv bioPinPred BioBdmaOut.qtype.pack bioSiliconStep bioRmap bioInv) :
    (∀ (seed msg : List UInt8) (dstAddr : BitVec 32),
      InVexMainSram dstAddr 16 →
      ∀ (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem),
        b0.Init → BioCryptoCleanBase bio0 →
        (∀ sramEnd bEnd bioEnd,
          VexEd25519_4BioCall cB seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd →
          words32ToBytes (readWordsFromSram sramEnd dstAddr 16) = ed25519SignRef seed msg ∧
          (∀ a, OutsideWordRange dstAddr 16 a → sramEnd a = sram0 a) ∧
          CleanBusState bEnd) ∧
        (∃ sramEnd bEnd bioEnd,
          VexEd25519_4BioCall cB seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd)) ∧
    (∀ (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4),
      unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype →
      (∀ (k : Nat) (r : BioRams4), k < 4 * (targetImemWriteList .ed25519_4bio).length →
        bioPinPred (feedBioRams4Wrap r
          (mkCryptoImemLoadTrace (targetImemWriteList .ed25519_4bio) k))) →
      TargetImemsLoaded .ed25519_4bio (imemsOfBioRams4
        (runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
          (mkCryptoImemLoadTrace (targetImemWriteList .ed25519_4bio))
          (4 * (targetImemWriteList .ed25519_4bio).length)).2)) ∧
    (∀ (a0 : BitVec BioBdmaState.qtype.size) (initRams : BioRams4),
      unpackBioSiliconState hBioBij bioInv a0 = QType.default BioBdmaState.qtype →
      (∀ (k : Nat) (r : BioRams4), k < 4 * phaseBImemWriteList.length →
        bioPinPred (feedBioRams4Wrap r (mkCryptoImemLoadTrace phaseBImemWriteList k))) →
      PhaseBImemLoaded (imemsOfBioRams4
        (runBioSiliconClosedLoop bioSiliconStep cryptoBioImemDec (a0, initRams)
          (mkCryptoImemLoadTrace phaseBImemWriteList) (4 * phaseBImemWriteList.length)).2)) ∧
    (∀ (r₁ r₂ : List (BitVec 32)), r₁.length = 8 → r₂.length = 8 → ∀ endPc : BitVec 32,
      KrakenKit.picoTraceCyclesImg ed25519_4core_c3
        ((Ed25519_4Bio.core3FullTr (Ed25519_4Bio.ed4BuildWitnesses r₁).c3).map Prod.fst) endPc =
      KrakenKit.picoTraceCyclesImg ed25519_4core_c3
        ((Ed25519_4Bio.core3FullTr (Ed25519_4Bio.ed4BuildWitnesses r₂).c3).map Prod.fst) endPc) ∧
    (∀ {F E : Type}
      (w : TwoEndpointWiring Baochip1xSiliconWrapIn.interp (BitVec 2319)
        BioBdmaSiliconWrapIn.qtype.interp (BitVec BioBdmaOut.qtype.size) F E)
      {gv gv' qv gb gb' qb f f' e},
      StatesRelated vexRmap vexInv qv gv → StatesRelated bioRmap bioInv qb gb →
      SiliconFunctionalPins (w.vexInOf f e) → bioPinPred (w.bioInOf f e) →
      coupledStep w vexSiliconStep bioSiliconStep (gv, gb, f) e (gv', gb', f') →
      ∃ qv' qb', coupledStep w vexQuartzStep bioQuartzStep (qv, qb, f) e (qv', qb', f') ∧
        StatesRelated vexRmap vexInv qv' gv' ∧ StatesRelated bioRmap bioInv qb' gb') :=
  ⟨fun seed msg dst hdst sr0 b0 bio0 hi hb =>
      vex_ed25519_4bio_concrete_safe_and_reachable cB seed msg dst hdst sr0 b0 bio0 hi hb,
   fun a0 initRams hi hp =>
      (bioSilicon_loads_crypto_target .ed25519_4bio hBioBij hBio a0 initRams hi hp).2.2,
   fun a0 initRams hi hp =>
      (bioSilicon_loads_phaseB hBioBij hBio a0 initRams hi hp).2.2,
   fun _ _ hr₁ hr₂ endPc =>
      Ed25519_4Bio.ed25519_4bio_core3_krakenKit_rtl_cycles_indep hr₁ hr₂ endPc,
   fun w _ _ _ _ _ _ _ _ _ hRV hRB hPV hPB hStep =>
      dualSilicon_crypto_wireTransfer w hVex hBio hRV hRB hPV hPB hStep⟩

end SiliconParams

end

/-! ## 5. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.dual_silicon_crypto_ff_count'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dual_silicon_crypto_ff_count

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.bioCryptoM0Addrs_valid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioCryptoM0Addrs_valid

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.endpointEq_of_vexSiliconStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpointEq_of_vexSiliconStep

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.bioSilicon_loads_crypto_target'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioSilicon_loads_crypto_target

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.bioSilicon_loads_phaseB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioSilicon_loads_phaseB

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.dualSilicon_crypto_wireTransfer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dualSilicon_crypto_wireTransfer

#assert_std3 all_6_bio_crypto_targets_vex_and_silicon_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
