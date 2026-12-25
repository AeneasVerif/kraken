/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi.Common

/-!
# Assembly-Level Per-Core Verification of `ed25519_3bio` (`Ed25519Multi.Core3PerCore`)

Per-core `BioIsa.stepCore` / `BioCoreSteps`, Quartz `qPicoRv32` stream refinement, and
uniform-PC constant-time proofs directly on the **exact linked bytes** of:
- `ImageDataEd25519.ed25519_3core_c0`
  (Core 0: `X`, `tbl_ymx`, SafeGCD `d`/`e`, Phase 5 pack + halt trap),
- `ImageDataEd25519.ed25519_3core_c1`
  (Core 1: `Y`, `tbl_ypx`, `const_L`, comb cmd gen, SafeGCD `f`/`g`),
- `ImageDataEd25519.ed25519_3core_c2`
  (Core 2: `Z`/`T`, `tbl_2dxy`, `const_inv2_590`, SWAR `divsteps_n`).

Zero `Kraken.RISCV.*` types appear in any public signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Crypto.Ed25519

@[expose] public section

/-! ## 1. Canonical 3-Core Addresses & Static Image Loading -/

abbrev ed3C0MainPc : BitVec 32 := 0x05f8#32
abbrev ed3C1MainPc : BitVec 32 := 0x0570#32
abbrev ed3C2MainPc : BitVec 32 := 0x059e#32

abbrev ed3C0HaltPc : BitVec 32 := 0x0734#32
abbrev ed3C1ParkPc : BitVec 32 := 0x0706#32
abbrev ed3C2ParkPc : BitVec 32 := 0x072c#32

/-- All 3 linked `ed25519_3core_c*` images loaded into local SRAMs of cores 0, 1, 2. -/
def ed3ImemsLoaded (sh : BioSharedState) : Prop :=
  bioCryptoImemLoaded ed25519_3core_c0 (sh.imems.get ⟨0, by decide⟩) ∧
  bioCryptoImemLoaded ed25519_3core_c1 (sh.imems.get ⟨1, by decide⟩) ∧
  bioCryptoImemLoaded ed25519_3core_c2 (sh.imems.get ⟨2, by decide⟩)

/-- Canonical fresh `Imem` vector loaded with exact `ed25519_3core_c{0,1,2}` images satisfies
`ed3ImemsLoaded`. -/
theorem ed3ImemsLoaded_init (sh : BioSharedState)
    (h0 : sh.imems.e0 = bioCryptoImageToImem ed25519_3core_c0)
    (h1 : sh.imems.e1 = bioCryptoImageToImem ed25519_3core_c1)
    (h2 : sh.imems.e2 = bioCryptoImageToImem ed25519_3core_c2) :
    ed3ImemsLoaded sh :=
  ⟨by
      rw [show sh.imems.get ⟨0, by decide⟩ = sh.imems.e0 from rfl, h0]
      exact bioCryptoImemLoaded_toImem _
        (bioCryptoImageWords_length_le_1024 _ ed25519_3core_c0_cert rfl),
   by
      rw [show sh.imems.get ⟨1, by decide⟩ = sh.imems.e1 from rfl, h1]
      exact bioCryptoImemLoaded_toImem _
        (bioCryptoImageWords_length_le_1024 _ ed25519_3core_c1_cert rfl),
   by
      rw [show sh.imems.get ⟨2, by decide⟩ = sh.imems.e2 from rfl, h2]
      exact bioCryptoImemLoaded_toImem _
        (bioCryptoImageWords_length_le_1024 _ ed25519_3core_c2_cert rfl)⟩

end

private theorem half0 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_3core_c0 (sh.imems.get ⟨0, by decide⟩))
    (pc : Nat) (hw : BitVec 16)
    (hg : getRegionHalf ed25519_3core_c0.textRegions (pc / 2) = some hw := by rfl)
    (he : pc % 2 = 0 := by decide) (hb : pc + 2 ≤ 1848 := by decide) :
    bioFetchHalf ⟨0, by decide⟩ sh (BitVec.ofNat 32 pc) = hw :=
  fetch_bioCryptoImage_half_of_region _ ed25519_3core_c0 sh h ed25519_3core_c0_cert
    (by decide) (by decide) pc hw he hb hg

private theorem half1 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_3core_c1 (sh.imems.get ⟨1, by decide⟩))
    (pc : Nat) (hw : BitVec 16)
    (hg : getRegionHalf ed25519_3core_c1.textRegions (pc / 2) = some hw := by rfl)
    (he : pc % 2 = 0 := by decide) (hb : pc + 2 ≤ 1800 := by decide) :
    bioFetchHalf ⟨1, by decide⟩ sh (BitVec.ofNat 32 pc) = hw :=
  fetch_bioCryptoImage_half_of_region _ ed25519_3core_c1 sh h ed25519_3core_c1_cert
    (by decide) (by decide) pc hw he hb hg

private theorem half2 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_3core_c2 (sh.imems.get ⟨2, by decide⟩))
    (pc : Nat) (hw : BitVec 16)
    (hg : getRegionHalf ed25519_3core_c2.textRegions (pc / 2) = some hw := by rfl)
    (he : pc % 2 = 0 := by decide) (hb : pc + 2 ≤ 1838 := by decide) :
    bioFetchHalf ⟨2, by decide⟩ sh (BitVec.ofNat 32 pc) = hw :=
  fetch_bioCryptoImage_half_of_region _ ed25519_3core_c2 sh h ed25519_3core_c2_cert
    (by decide) (by decide) pc hw he hb hg

private theorem startWord0 (cid : CoreId) (img : BioCryptoImage) {sh : BioSharedState}
    (h : bioCryptoImemLoaded img (sh.imems.get cid))
    (hc : checkBioCryptoImage img = true)
    (hfit : img.textBytes + img.padBytes ≤ 4096 := by decide)
    (hpad : (img.textBytes + img.padBytes) % 4 = 0 := by decide)
    (hb : 4 ≤ img.textBytes := by decide)
    (h0 : getRegionHalf img.textRegions 0 = some 0x1137#16 := by rfl)
    (h1 : getRegionHalf img.textRegions 1 = some 0x0000#16 := by rfl) :
    bioFetchWord32 cid sh 0#32 = 0x00001137#32 :=
  fetch_bioCryptoImage_word32_of_region cid img sh h hc hfit hpad 0 0x1137#16 0x0000#16
    (by decide) hb h0 h1

private theorem ed3_rodata8 (cid : CoreId) (img : BioCryptoImage) {sh : BioSharedState}
    (h : bioCryptoImemLoaded img (sh.imems.get cid))
    (hc : checkBioCryptoImage img = true)
    (baseAddr : BitVec 32) (off : Nat) (ws : List (BitVec 32))
    (hb : ∀ k < 8,
      baseAddr + BitVec.ofNat 32 (4 * k) = BitVec.ofNat 32 (img.rodataBase + 4 * (off + k)))
    (hws : (List.range 8).map (fun k => getChunked img.rodataChunks (off + k)) = ws.map some)
    (hro : img.rodataBase = img.textBytes + img.padBytes := by rfl)
    (hfit : img.rodataBase + img.rodataBytes ≤ 4096 := by decide)
    (hk : (off + 7) * 4 < img.rodataBytes := by decide) :
    bioRead8 cid sh baseAddr = ws := by
  have hlen : ws.length = 8 := by
    have := congrArg List.length hws
    simp at this
    omega
  apply List.ext_getElem (by simp [bioRead8, hlen])
  intro k hk1 hk2
  have h8 : k < 8 := by
    simp [bioRead8] at hk1
    exact hk1
  have hg : getChunked img.rodataChunks (off + k) = some (ws[k]'hk2) := by
    have hidx := congrArg (fun l => l[k]?) hws
    simp only [List.getElem?_map, List.getElem?_range h8, List.getElem?_eq_getElem hk2,
      Option.map_some] at hidx
    exact Option.some.inj hidx
  simp only [bioRead8, List.getElem_map, List.getElem_range]
  rw [hb k h8]
  exact read_bioCryptoImage_rodata_of_chunk cid img sh h hc hro hfit (off + k) _ (by omega) hg

public section

/-! ## 2. Exact `.rodata` Constant Verification (`const_L`, `const_inv2_590`) -/

/-- Exact linked `.rodata` read on Core 1 at `0x0f08` recovers the 8-word Ed25519 group order
`const_L` (`= edL`), and Core 2 at `0x0f30` recovers `const_inv2_590` (`= 2^-590 mod p`). -/
theorem ed25519_3core_rodata_consts (sh : BioSharedState) (h : ed3ImemsLoaded sh) :
    bioRead8 ⟨1, by decide⟩ sh 0x0f08#32 = ed25519ConstLWords ∧
    leBytesToNat (bytes32OfWords8 (bioRead8 ⟨1, by decide⟩ sh 0x0f08#32)) = edL ∧
    bioRead8 ⟨2, by decide⟩ sh 0x0f30#32 = safeGcdE0Words ∧
    leBytesToNat (bytes32OfWords8 (bioRead8 ⟨2, by decide⟩ sh 0x0f30#32)) = inv2_590 :=
  have hL : bioRead8 ⟨1, by decide⟩ sh 0x0f08#32 = ed25519ConstLWords :=
    ed3_rodata8 _ _ h.2.1 ed25519_3core_c1_cert 0x0f08#32 512 ed25519ConstLWords
      (fun k hk => BitVec.eq_of_toNat_eq (by
        change (0x0f08 + (4 * k) % 2 ^ 32) % 2 ^ 32 = (0x0708 + 4 * (512 + k)) % 2 ^ 32
        omega)) rfl
  have hE : bioRead8 ⟨2, by decide⟩ sh 0x0f30#32 = safeGcdE0Words :=
    ed3_rodata8 _ _ h.2.2 ed25519_3core_c2_cert 0x0f30#32 512 safeGcdE0Words
      (fun k hk => BitVec.eq_of_toNat_eq (by
        change (0x0f30 + (4 * k) % 2 ^ 32) % 2 ^ 32 = (0x0730 + 4 * (512 + k)) % 2 ^ 32
        omega)) rfl
  ⟨hL, hL ▸ ed25519ConstLWords_eq_edL, hE, hE ▸ safeGcdE0Words_eq_inv2_590⟩

/-! ## 3. Exact `_start` → `main` Per-Core `BioCoreSteps` Proofs (All 3 Binaries) -/

/-- Core 0 exact linked `_start` (`0x0000: lui sp, 1; c.j +1524`) reaches `main = 0x05f8`
with `sp = 0x1000` in 2 `BioCoreSteps`. -/
theorem ed25519_3core_c0_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (h : bioCryptoImemLoaded ed25519_3core_c0 (sh.imems.get ⟨0, by decide⟩))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    BioCoreSteps ⟨0, by decide⟩ 2 c sh
      { c with pc := ed3C0MainPc, regs := { c.regs with X2 := 0x1000#32 } } sh :=
  stepCore_start_to_main_16 _ c sh e0 e1 0xabd5#16 1524 ed3C0MainPc hnt hnp hpc
    (half0 h 0 0x1137#16) (startWord0 _ _ h ed25519_3core_c0_cert)
    (half0 h 4 0xabd5#16) bioIsJump16_3c0 (by decide)

/-- Core 1 exact linked `_start` (`0x0000: lui sp, 1; c.j +1388`) reaches `main = 0x0570`
with `sp = 0x1000` in 2 `BioCoreSteps`. -/
theorem ed25519_3core_c1_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (h : bioCryptoImemLoaded ed25519_3core_c1 (sh.imems.get ⟨1, by decide⟩))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    BioCoreSteps ⟨1, by decide⟩ 2 c sh
      { c with pc := ed3C1MainPc, regs := { c.regs with X2 := 0x1000#32 } } sh :=
  stepCore_start_to_main_16 _ c sh e0 e1 0xa3b5#16 1388 ed3C1MainPc hnt hnp hpc
    (half1 h 0 0x1137#16) (startWord0 _ _ h ed25519_3core_c1_cert)
    (half1 h 4 0xa3b5#16) bioIsJump16_3c1 (by decide)

/-- Core 2 exact linked `_start` (`0x0000: lui sp, 1; c.j +1434`) reaches `main = 0x059e`
with `sp = 0x1000` in 2 `BioCoreSteps`. -/
theorem ed25519_3core_c2_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (h : bioCryptoImemLoaded ed25519_3core_c2 (sh.imems.get ⟨2, by decide⟩))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    BioCoreSteps ⟨2, by decide⟩ 2 c sh
      { c with pc := ed3C2MainPc, regs := { c.regs with X2 := 0x1000#32 } } sh :=
  stepCore_start_to_main_16 _ c sh e0 e1 0xab69#16 1434 ed3C2MainPc hnt hnp hpc
    (half2 h 0 0x1137#16) (startWord0 _ _ h ed25519_3core_c2_cert)
    (half2 h 4 0xab69#16) bioIsJump16_3c2 (by decide)

/-! ## 4. Exact Finalized `3b-Ed` Synchronization & Protocol-Site Proofs -/

/-- Exact `3b-Ed` init `ev0` (bit 0, mask 1) wait+clear on Core 0 at `0x0620..0x0624`:
blocks with `.blocked .event` when `ev0` is unset and clears bit 0 in 3 `BioCoreSteps` when set. -/
theorem ed25519_3core_c0_wait_ev0_exact (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (h : bioCryptoImemLoaded ed25519_3core_c0 (sh.imems.get ⟨0, by decide⟩))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0620#32) :
    let mask := c.regs.X10
    let c1 : BioCoreState := { c with pc := 0x0622#32, eventMask := mask }
    stepCore ⟨0, by decide⟩ c sh e0 = (c1, sh, .stepped) ∧
    (mask ≠ 0#32 → (mask &&& sh.aggregatedEvents) = 0#32 →
      stepCore ⟨0, by decide⟩ c1 sh e1 = (c1, sh, .blocked .event)) ∧
    ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
      BioCoreSteps ⟨0, by decide⟩ 3 c sh
        { c with
          pc := 0x0626#32
          regs := { c.regs with X11 := sh.aggregatedEvents }
          eventMask := mask }
        { sh with eventBits := sh.eventBits &&& ~~~(mask.extractLsb' 0 24) }) :=
  stepCore_waitEv_inline _ c sh e0 e1 e2 0x0620#32 hnt hnp hpc (by decide)
    (half0 h 0x0620 0x8daa#16) (half0 h 0x0622 0x85fa#16)
    (half0 h 0x0624 0x8eaa#16)

/-- Exact `3b-Ed` W2 `ev2` (bit 2, mask 4) wait+clear on Core 1 at `0x062e..0x0632`, plus
W4 `ev1` (bit 1, mask 2) set at `0x0650` (`mv x28, a0`) and Phase 4 `f_sign -> x16` at `0x06e8`. -/
theorem ed25519_3core_c1_sync_and_fsign_exact (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (h : bioCryptoImemLoaded ed25519_3core_c1 (sh.imems.get ⟨1, by decide⟩))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    (c.pc = 0x062e#32 →
      let mask := c.regs.X10
      let c1 : BioCoreState := { c with pc := 0x0630#32, eventMask := mask }
      stepCore ⟨1, by decide⟩ c sh e0 = (c1, sh, .stepped) ∧
      (mask ≠ 0#32 → (mask &&& sh.aggregatedEvents) = 0#32 →
        stepCore ⟨1, by decide⟩ c1 sh e1 = (c1, sh, .blocked .event)) ∧
      ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
        BioCoreSteps ⟨1, by decide⟩ 3 c sh
          { c with
            pc := 0x0634#32
            regs := { c.regs with X11 := sh.aggregatedEvents }
            eventMask := mask }
          { sh with eventBits := sh.eventBits &&& ~~~(mask.extractLsb' 0 24) })) ∧
    (c.pc = 0x0650#32 →
      stepCore ⟨1, by decide⟩ c sh e0 =
        ({ c with pc := 0x0652#32 },
         { sh with eventBits := sh.eventBits ||| c.regs.X10.extractLsb' 0 24 }, .stepped)) ∧
    (c.pc = 0x06e8#32 → (sh.fifos.get ⟨0, by decide⟩).writable = true →
      stepCore ⟨1, by decide⟩ c sh e0 =
        ({ c with pc := 0x06ea#32 },
         { sh with fifos :=
            sh.fifos.set ⟨0, by decide⟩ ((sh.fifos.get ⟨0, by decide⟩).push c.regs.X15) },
         .stepped)) :=
  ⟨fun hpc => stepCore_waitEv_inline _ c sh e0 e1 e2 0x062e#32 hnt hnp hpc (by decide)
      (half1 h 0x062e 0x8daa#16) (half1 h 0x0630 0x85fa#16)
      (half1 h 0x0632 0x8eaa#16),
   fun hpc => by
    have hs := stepCore_setEv_a0 ⟨1, by decide⟩ c sh e0 hnt hnp (hpc ▸ by decide)
      (hpc ▸ half1 h 0x0650 0x8e2a#16)
    rwa [hpc, show (0x0650#32 + 2#32) &&& ~~~1#32 = 0x0652#32 by decide] at hs,
   fun hpc hw => by
    have hs := stepCore_pushFifo0_a5 ⟨1, by decide⟩ c sh e0 hnt hnp (hpc ▸ by decide) hw
      (hpc ▸ half1 h 0x06e8 0x883e#16)
    rwa [hpc, show (0x06e8#32 + 2#32) &&& ~~~1#32 = 0x06ea#32 by decide] at hs⟩

/-- Exact `3b-Ed` Core 2 protocol enforcement on exact linked bytes:
1. Init `ev0` set (`0x05c0`),
2. W2 `cmd_hi` (`0x0654: mv a4, x17`) and `cmd_lo` (`0x0656: mv a3, x17`) popped strictly
   BEFORE setting `ev2` (`0x065e: mv x28, a0`, mask 4),
3. W4 `ev1` (mask 2) wait+clear (`0x069e..0x06a2`) strictly BEFORE `c2_pop_x19` (`0x06a6`). -/
theorem ed25519_3core_c2_cmd_before_ev2_and_w4_ev1 (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (h : bioCryptoImemLoaded ed25519_3core_c2 (sh.imems.get ⟨2, by decide⟩))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    (c.pc = 0x05c0#32 →
      stepCore ⟨2, by decide⟩ c sh e0 =
        ({ c with pc := 0x05c2#32 },
         { sh with eventBits := sh.eventBits ||| c.regs.X13.extractLsb' 0 24 }, .stepped)) ∧
    (∀ cmdHi cmdLo rest, c.pc = 0x0654#32 →
      (sh.fifos.get ⟨1, by decide⟩).entries = cmdHi :: cmdLo :: rest →
      BioCoreSteps ⟨2, by decide⟩ 2 c sh
        { c with pc := 0x0658#32, regs := { c.regs with X14 := cmdHi, X13 := cmdLo } }
        { sh with fifos := sh.fifos.set ⟨1, by decide⟩ ⟨rest, cmdLo⟩ }) ∧
    (c.pc = 0x065e#32 →
      stepCore ⟨2, by decide⟩ c sh e0 =
        ({ c with pc := 0x0660#32 },
         { sh with eventBits := sh.eventBits ||| c.regs.X10.extractLsb' 0 24 }, .stepped)) ∧
    (c.pc = 0x069e#32 →
      let mask := c.regs.X10
      let c1 : BioCoreState := { c with pc := 0x06a0#32, eventMask := mask }
      stepCore ⟨2, by decide⟩ c sh e0 = (c1, sh, .stepped) ∧
      (mask ≠ 0#32 → (mask &&& sh.aggregatedEvents) = 0#32 →
        stepCore ⟨2, by decide⟩ c1 sh e1 = (c1, sh, .blocked .event)) ∧
      ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
        BioCoreSteps ⟨2, by decide⟩ 3 c sh
          { c with
            pc := 0x06a4#32
            regs := { c.regs with X11 := sh.aggregatedEvents }
            eventMask := mask }
          { sh with eventBits := sh.eventBits &&& ~~~(mask.extractLsb' 0 24) })) :=
  ⟨fun hpc => by
    have hs := stepCore_setEv_a3 ⟨2, by decide⟩ c sh e0 hnt hnp (hpc ▸ by decide)
      (hpc ▸ half2 h 0x05c0 0x8e36#16)
    rwa [hpc, show (0x05c0#32 + 2#32) &&& ~~~1#32 = 0x05c2#32 by decide] at hs,
   fun cmdHi cmdLo rest hpc hf1 => by
    have hr0 : (sh.fifos.get ⟨1, by decide⟩).readable = true := by
      unfold BioFifo.readable
      rw [hf1]
      rfl
    have hpop0 : (sh.fifos.get ⟨1, by decide⟩).pop = (cmdHi, ⟨cmdLo :: rest, cmdHi⟩) := by
      unfold BioFifo.pop
      rw [hf1]
    have hs0 := stepCore_popFifo_a4 ⟨2, by decide⟩ ⟨1, by decide⟩ c sh e0 hnt hnp
      (hpc ▸ by decide) hr0 (hpc ▸ half2 h 0x0654 0x8746#16)
    rw [hpop0, hpc, show (0x0654#32 + 2#32) &&& ~~~1#32 = 0x0656#32 by decide] at hs0
    let c1 : BioCoreState := { c with pc := 0x0656#32, regs := { c.regs with X14 := cmdHi } }
    let sh1 : BioSharedState :=
      { sh with fifos := sh.fifos.set ⟨1, by decide⟩ ⟨cmdLo :: rest, cmdHi⟩ }
    have hs1 := stepCore_popFifo1_a3 ⟨2, by decide⟩ c1 sh1 e1 hnt hnp
      (show (0x0656#32 &&& ~~~1#32 : BitVec 32) = 0x0656#32 by decide) rfl
      (half2 (by simpa only [sh1] using h) 0x0656 0x86c6#16)
    change stepCore ⟨2, by decide⟩ c1 sh1 e1 =
      ({ c1 with pc := (0x0656#32 + 2#32) &&& ~~~1#32, regs := { c1.regs with X13 := cmdLo } },
       { sh1 with fifos := sh1.fifos.set ⟨1, by decide⟩ ⟨rest, cmdLo⟩ }, .stepped) at hs1
    have hset : sh1.fifos.set ⟨1, by decide⟩ ⟨rest, cmdLo⟩ =
        sh.fifos.set ⟨1, by decide⟩ ⟨rest, cmdLo⟩ := by
      simp only [sh1, Vec4.set]
    rw [show (0x0656#32 + 2#32) &&& ~~~1#32 = 0x0658#32 by decide, hset] at hs1
    exact .step e0 (by simpa only [c1, sh1] using hs0) (.step e1 hs1 (.zero _ _)),
   fun hpc => by
    have hs := stepCore_setEv_a0 ⟨2, by decide⟩ c sh e0 hnt hnp (hpc ▸ by decide)
      (hpc ▸ half2 h 0x065e 0x8e2a#16)
    rwa [hpc, show (0x065e#32 + 2#32) &&& ~~~1#32 = 0x0660#32 by decide] at hs,
   fun hpc => stepCore_waitEv_inline _ c sh e0 e1 e2 0x069e#32 hnt hnp hpc (by decide)
      (half2 h 0x069e 0x8daa#16) (half2 h 0x06a0 0x85fa#16)
      (half2 h 0x06a2 0x8eaa#16)⟩

/-- Exact termination sites on linked `ed25519_3core_c{0,1,2}` bytes:
Core 0 traps cleanly at `0x0734` (`0x0000#16`), while Cores 1 (`0x0706`) and 2 (`0x072c`)
park indefinitely at `0xa001#16` (`c.j +0`) with zero state mutation under arbitrary `env`. -/
theorem ed25519_3core_halt_and_park_exact (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (h : ed3ImemsLoaded sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    (c.pc = ed3C0HaltPc →
      stepCore ⟨0, by decide⟩ c sh env = ({ c with trapped := true }, sh, .trapped)) ∧
    (c.pc = ed3C1ParkPc → stepCore ⟨1, by decide⟩ c sh env = (c, sh, .stepped)) ∧
    (c.pc = ed3C2ParkPc → stepCore ⟨2, by decide⟩ c sh env = (c, sh, .stepped)) :=
  ⟨fun hpc => stepCore_haltTrap_zero _ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half0 h.1 0x0734 0x0000#16),
   fun hpc => stepCore_park_cJ_zero _ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half1 h.2.1 0x0706 0xa001#16),
   fun hpc => stepCore_park_cJ_zero _ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half2 h.2.2 0x072c 0xa001#16)⟩

/-! ## 5. Quartz `qPicoRv32` Hardware Stream Lifts & Uniform-PC CT -/

/-- Quartz `qPicoRv32` hardware lift for Core 1 & Core 2 parking loops (`0x0706` / `0x072c`):
lifts arbitrary `n`-step parked execution directly onto fabricated `runPicoCoreStream` under
arbitrary `BusLive` memory wait states and arbitrary per-cycle environments. -/
theorem ed25519_3core_workers_qPicoRv32_park_lift (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (sh : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool)
    (t0 n : Nat) (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core sh)
    (h : ed3ImemsLoaded sh) (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hnoq : NoQuantaRdAt cid sh (core.pc + 2#32))
    (hcid : (cid = ⟨1, by decide⟩ ∧ core.pc = ed3C1ParkPc) ∨
            (cid = ⟨2, by decide⟩ ∧ core.pc = ed3C2ParkPc)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream cid q sh envs readys t0 K = (q', sh) ∧
      CoreBoundaryRel cid q' core sh := by
  rcases hcid with ⟨rfl, hpc⟩ | ⟨rfl, hpc⟩
  · exact qPicoRv32_park_cJ_zero_lift _ q core sh envs readys t0 n hlive hrel
      hnt hnp (hpc ▸ by decide) (hpc ▸ half1 h.2.1 0x0706 0xa001#16) hnoq
  · exact qPicoRv32_park_cJ_zero_lift _ q core sh envs readys t0 n hlive hrel
      hnt hnp (hpc ▸ by decide) (hpc ▸ half2 h.2.2 0x072c 0xa001#16) hnoq

/-- Per-core Uniform-PC Constant-Time property for all 3 `ed25519_3core_c*` binaries:
boot (`_start -> main`) produces an identical `corePcTrace = [0#32, 4#32]` regardless of
arbitrary initial register contents or secret FIFO payloads. -/
theorem ed25519_3core_uniform_pc_ct (cid : CoreId) (c1 c2 : BioCoreState)
    (sh1 sh2 : BioSharedState) (e0 e1 : BioCoreEnv)
    (h1 : ed3ImemsLoaded sh1) (h2 : ed3ImemsLoaded sh2)
    (hnt1 : c1.trapped = false) (hnp1 : c1.pendingWb = none) (hpc1 : c1.pc = 0#32)
    (hnt2 : c2.trapped = false) (hnp2 : c2.pendingWb = none) (hpc2 : c2.pc = 0#32)
    (hcid : cid = ⟨0, by decide⟩ ∨ cid = ⟨1, by decide⟩ ∨ cid = ⟨2, by decide⟩) :
    corePcTrace cid c1 sh1 [e0, e1] = corePcTrace cid c2 sh2 [e0, e1] ∧
    corePcTrace cid c1 sh1 [e0, e1] = [0#32, 4#32] := by
  have hboot : ∀ c sh (h : ed3ImemsLoaded sh) (hnt : c.trapped = false)
      (hnp : c.pendingWb = none) (hpc : c.pc = 0#32),
      corePcTrace cid c sh [e0, e1] = [0#32, 4#32] := fun c sh h hnt hnp hpc => by
    have hst : stepCore cid c sh e0 =
        ({ c with pc := 4#32, regs := { c.regs with X2 := 0x1000#32 } }, sh, .stepped) := by
      rcases hcid with rfl | rfl | rfl
      · exact stepCore_start_lui_sp1 _ c sh e0 hnt hnp hpc (half0 h.1 0 0x1137#16)
          (startWord0 _ _ h.1 ed25519_3core_c0_cert)
      · exact stepCore_start_lui_sp1 _ c sh e0 hnt hnp hpc (half1 h.2.1 0 0x1137#16)
          (startWord0 _ _ h.2.1 ed25519_3core_c1_cert)
      · exact stepCore_start_lui_sp1 _ c sh e0 hnt hnp hpc (half2 h.2.2 0 0x1137#16)
          (startWord0 _ _ h.2.2 ed25519_3core_c2_cert)
    simp only [corePcTrace, hst, hpc]
  have hp1 := hboot c1 sh1 h1 hnt1 hnp1 hpc1
  have hp2 := hboot c2 sh2 h2 hnt2 hnp2 hpc2
  exact ⟨hp1.trans hp2.symm, hp1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi
