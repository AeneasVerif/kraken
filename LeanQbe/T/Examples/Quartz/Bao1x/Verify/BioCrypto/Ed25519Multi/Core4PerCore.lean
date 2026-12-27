/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi.Common

/-!
# Assembly-Level Per-Core Verification of `ed25519_4bio` Phase A (`Ed25519Multi.Core4PerCore`)

Per-core `BioIsa.stepCore` / `BioCoreSteps`, Quartz `qPicoRv32` stream refinement, and
uniform-PC constant-time proofs directly on the **exact linked bytes** of the 4 Phase-A binaries:
- `ImageDataEd25519.ed25519_4core_c0`
  (Core 0: `X`, `tbl_ymx`, `MUL_A_FIFO_EV=16`, SafeGCD `d`, halt trap),
- `ImageDataEd25519.ed25519_4core_c1`
  (Core 1: `Y`, `tbl_ypx`, `MUL_A_FIFO_EV=32`, `pt_dbl` `G_neg` drain, SafeGCD `e`),
- `ImageDataEd25519.ed25519_4core_c2`
  (Core 2: `Z`, `const_L`, `const_inv2_590`, SWAR `divsteps_swar_half`, Phase 5 pack),
- `ImageDataEd25519.ed25519_4core_c3`
  (Core 3: `T`, `tbl_2dxy`, `MUL_A_FIFO_EV=8`, SafeGCD `f`/`g`, `f_sign -> x19`).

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

/-! ## 1. Canonical 4-Core Phase-A Addresses & Static Image Loading -/

abbrev ed4C0MainPc : BitVec 32 := 0x0698#32
abbrev ed4C1MainPc : BitVec 32 := 0x069e#32
abbrev ed4C2MainPc : BitVec 32 := 0x0c84#32
abbrev ed4C3MainPc : BitVec 32 := 0x0654#32

abbrev ed4C0HaltPc : BitVec 32 := 0x0762#32
abbrev ed4C1ParkPc : BitVec 32 := 0x0760#32
abbrev ed4C2ParkPc : BitVec 32 := 0x0e94#32
abbrev ed4C3ParkPc : BitVec 32 := 0x0764#32

private theorem bioIsJump16_of_eq_local (lo : BitVec 16) (ofs : Int)
    (h16 : lo.extractLsb' 0 2 ≠ 3#2)
    (hdec : bioDecode lo (0#16 ++ lo) =
      some ⟨⟨.JAL .x0 (.int64 (Int64.ofInt ofs))⟩, 2, .x0, .x0, false, false, none⟩) :
    bioIsJump16 lo ofs = true := by
  simp only [bioIsJump16, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨h16, hdec⟩

theorem bioIsJump16_4c0_v2 : bioIsJump16 0xad51#16 1684 = true :=
  bioIsJump16_of_eq_local _ _ (by decide) rfl
theorem bioIsJump16_4c1_v2 : bioIsJump16 0xad69#16 1690 = true :=
  bioIsJump16_of_eq_local _ _ (by decide) rfl
theorem bioIsJump32_4c2_v2 : bioIsJump32 0x4810006f#32 3200 = true := by
  simp only [bioIsJump32, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide, rfl⟩
theorem bioIsJump16_4c3_v2 : bioIsJump16 0xad81#16 1616 = true :=
  bioIsJump16_of_eq_local _ _ (by decide) rfl

/-- All 4 linked `ed25519_4core_c*` Phase-A images loaded into local SRAMs of cores 0..3. -/
def ed4ImemsLoaded (sh : BioSharedState) : Prop :=
  bioCryptoImemLoaded ed25519_4core_c0 (sh.imems.get ⟨0, by decide⟩) ∧
  bioCryptoImemLoaded ed25519_4core_c1 (sh.imems.get ⟨1, by decide⟩) ∧
  bioCryptoImemLoaded ed25519_4core_c2 (sh.imems.get ⟨2, by decide⟩) ∧
  bioCryptoImemLoaded ed25519_4core_c3 (sh.imems.get ⟨3, by decide⟩)

/-- Canonical fresh `Imem` vector loaded with exact `ed25519_4core_c{0,1,2,3}` Phase-A images
satisfies `ed4ImemsLoaded`. -/
theorem ed4ImemsLoaded_init (sh : BioSharedState)
    (h0 : sh.imems.e0 = bioCryptoImageToImem ed25519_4core_c0)
    (h1 : sh.imems.e1 = bioCryptoImageToImem ed25519_4core_c1)
    (h2 : sh.imems.e2 = bioCryptoImageToImem ed25519_4core_c2)
    (h3 : sh.imems.e3 = bioCryptoImageToImem ed25519_4core_c3) :
    ed4ImemsLoaded sh :=
  ⟨by
      rw [show sh.imems.get ⟨0, by decide⟩ = sh.imems.e0 from rfl, h0]
      exact bioCryptoImemLoaded_toImem _
        (bioCryptoImageWords_length_le_1024 _ ed25519_4core_c0_cert rfl),
   by
      rw [show sh.imems.get ⟨1, by decide⟩ = sh.imems.e1 from rfl, h1]
      exact bioCryptoImemLoaded_toImem _
        (bioCryptoImageWords_length_le_1024 _ ed25519_4core_c1_cert rfl),
   by
      rw [show sh.imems.get ⟨2, by decide⟩ = sh.imems.e2 from rfl, h2]
      exact bioCryptoImemLoaded_toImem _
        (bioCryptoImageWords_length_le_1024 _ ed25519_4core_c2_cert rfl),
   by
      rw [show sh.imems.get ⟨3, by decide⟩ = sh.imems.e3 from rfl, h3]
      exact bioCryptoImemLoaded_toImem _
        (bioCryptoImageWords_length_le_1024 _ ed25519_4core_c3_cert rfl)⟩

end

private theorem half0 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_4core_c0 (sh.imems.get ⟨0, by decide⟩))
    (pc : Nat) (hw : BitVec 16) (hg : getRegionHalf ed25519_4core_c0.textRegions (pc / 2) = some hw)
    (he : pc % 2 = 0 := by decide) (hb : pc + 2 ≤ 1892 := by decide) :
    bioFetchHalf ⟨0, by decide⟩ sh (BitVec.ofNat 32 pc) = hw :=
  fetch_bioCryptoImage_half_of_region _ ed25519_4core_c0 sh h ed25519_4core_c0_cert
    (by decide) (by decide) pc hw he hb hg

private theorem half1 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_4core_c1 (sh.imems.get ⟨1, by decide⟩))
    (pc : Nat) (hw : BitVec 16) (hg : getRegionHalf ed25519_4core_c1.textRegions (pc / 2) = some hw)
    (he : pc % 2 = 0 := by decide) (hb : pc + 2 ≤ 1890 := by decide) :
    bioFetchHalf ⟨1, by decide⟩ sh (BitVec.ofNat 32 pc) = hw :=
  fetch_bioCryptoImage_half_of_region _ ed25519_4core_c1 sh h ed25519_4core_c1_cert
    (by decide) (by decide) pc hw he hb hg

private theorem half2 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_4core_c2 (sh.imems.get ⟨2, by decide⟩))
    (pc : Nat) (hw : BitVec 16) (hg : getRegionHalf ed25519_4core_c2.textRegions (pc / 2) = some hw)
    (he : pc % 2 = 0 := by decide) (hb : pc + 2 ≤ 3748 := by decide) :
    bioFetchHalf ⟨2, by decide⟩ sh (BitVec.ofNat 32 pc) = hw :=
  fetch_bioCryptoImage_half_of_region _ ed25519_4core_c2 sh h ed25519_4core_c2_cert
    (by decide) (by decide) pc hw he hb hg

private theorem half3 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_4core_c3 (sh.imems.get ⟨3, by decide⟩))
    (pc : Nat) (hw : BitVec 16) (hg : getRegionHalf ed25519_4core_c3.textRegions (pc / 2) = some hw)
    (he : pc % 2 = 0 := by decide) (hb : pc + 2 ≤ 1894 := by decide) :
    bioFetchHalf ⟨3, by decide⟩ sh (BitVec.ofNat 32 pc) = hw :=
  fetch_bioCryptoImage_half_of_region _ ed25519_4core_c3 sh h ed25519_4core_c3_cert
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

private theorem ed4_c2_rodata8 {sh : BioSharedState}
    (h : bioCryptoImemLoaded ed25519_4core_c2 (sh.imems.get ⟨2, by decide⟩))
    (off : Nat) (ws : List (BitVec 32))
    (hws : (List.range 8).map (fun k =>
      getChunked ed25519_4core_c2.rodataChunks (off + k)) = ws.map some)
    (hoff : off + 7 < 16 := by decide) :
    bioRead8 ⟨2, by decide⟩ sh (BitVec.ofNat 32 (0x0ea4 + 4 * off)) = ws := by
  have hlen : ws.length = 8 := by
    have := congrArg List.length hws
    simp at this
    omega
  apply List.ext_getElem (by simp [bioRead8, hlen])
  intro k hk1 hk2
  have h8 : k < 8 := by
    simp [bioRead8] at hk1
    exact hk1
  have ha : BitVec.ofNat 32 (0x0ea4 + 4 * off) + BitVec.ofNat 32 (4 * k) =
      BitVec.ofNat 32 (ed25519_4core_c2.rodataBase + 4 * (off + k)) :=
    BitVec.eq_of_toNat_eq (by
      change ((0x0ea4 + 4 * off) % 2 ^ 32 + (4 * k) % 2 ^ 32) % 2 ^ 32 =
        (0x0ea4 + 4 * (off + k)) % 2 ^ 32
      omega)
  have hg : getChunked ed25519_4core_c2.rodataChunks (off + k) = some (ws[k]'hk2) := by
    have hidx := congrArg (fun l => l[k]?) hws
    simp only [List.getElem?_map, List.getElem?_range h8, List.getElem?_eq_getElem hk2,
      Option.map_some] at hidx
    exact Option.some.inj hidx
  simp only [bioRead8, List.getElem_map, List.getElem_range]
  rw [ha]
  exact read_bioCryptoImage_rodata_of_chunk _ _ sh h ed25519_4core_c2_cert rfl (by decide)
    (off + k) _ (by
      change (off + k) * 4 < 64
      omega) hg

public section

/-! ## 2. Exact `.rodata` Constant Verification (`const_L` & `const_inv2_590` on Core 2) -/

/-- Exact linked `.rodata` reads on Core 2 recover `const_L` (`= edL`) at `0x0ea4` and
`const_inv2_590` (`= 2^-590 mod p`) at `0x0ec4`. -/
theorem ed25519_4core_c2_rodata_consts (sh : BioSharedState) (h : ed4ImemsLoaded sh) :
    bioRead8 ⟨2, by decide⟩ sh 0x0ea4#32 = ed25519ConstLWords ∧
    leBytesToNat (bytes32OfWords8 (bioRead8 ⟨2, by decide⟩ sh 0x0ea4#32)) = edL ∧
    bioRead8 ⟨2, by decide⟩ sh 0x0ec4#32 = safeGcdE0Words ∧
    leBytesToNat (bytes32OfWords8 (bioRead8 ⟨2, by decide⟩ sh 0x0ec4#32)) = inv2_590 :=
  have hL : bioRead8 ⟨2, by decide⟩ sh 0x0ea4#32 = ed25519ConstLWords :=
    ed4_c2_rodata8 h.2.2.1 0 _ rfl
  have hE : bioRead8 ⟨2, by decide⟩ sh 0x0ec4#32 = safeGcdE0Words :=
    ed4_c2_rodata8 h.2.2.1 8 _ rfl
  ⟨hL, hL ▸ ed25519ConstLWords_eq_edL, hE, hE ▸ safeGcdE0Words_eq_inv2_590⟩

/-! ## 3. Exact `_start` → `main` Per-Core `BioCoreSteps` Proofs (All 4 Phase-A Binaries) -/

/-- All 4 Phase-A binaries (`c0..c3`) execute exact linked `_start` (`lui sp, 1; j main`)
in 2 `BioCoreSteps`, reaching `main` (`0x0698`, `0x069e`, `0x0c84`, `0x0654`) with `sp = 0x1000`. -/
theorem ed25519_4core_all_start_to_main (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (h : ed4ImemsLoaded sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32) :
    BioCoreSteps ⟨0, by decide⟩ 2 c sh
      { c with pc := ed4C0MainPc, regs := { c.regs with X2 := 0x1000#32 } } sh ∧
    BioCoreSteps ⟨1, by decide⟩ 2 c sh
      { c with pc := ed4C1MainPc, regs := { c.regs with X2 := 0x1000#32 } } sh ∧
    BioCoreSteps ⟨2, by decide⟩ 2 c sh
      { c with pc := ed4C2MainPc, regs := { c.regs with X2 := 0x1000#32 } } sh ∧
    BioCoreSteps ⟨3, by decide⟩ 2 c sh
      { c with pc := ed4C3MainPc, regs := { c.regs with X2 := 0x1000#32 } } sh :=
  ⟨stepCore_start_to_main_16 _ c sh e0 e1 0xad51#16 1684 ed4C0MainPc hnt hnp hpc
      (half0 h.1 0 0x1137#16 rfl) (startWord0 _ _ h.1 ed25519_4core_c0_cert)
      (half0 h.1 4 0xad51#16 rfl) bioIsJump16_4c0_v2 (by decide),
   stepCore_start_to_main_16 _ c sh e0 e1 0xad69#16 1690 ed4C1MainPc hnt hnp hpc
      (half1 h.2.1 0 0x1137#16 rfl) (startWord0 _ _ h.2.1 ed25519_4core_c1_cert)
      (half1 h.2.1 4 0xad69#16 rfl) bioIsJump16_4c1_v2 (by decide),
   stepCore_start_to_main_32 _ c sh e0 e1 0x4810006f#32 3200 ed4C2MainPc hnt hnp hpc
      (half2 h.2.2.1 0 0x1137#16 rfl) (startWord0 _ _ h.2.2.1 ed25519_4core_c2_cert)
      (half2 h.2.2.1 4 0x006f#16 rfl)
      (fetch_bioCryptoImage_word32_of_region _ _ sh h.2.2.1 ed25519_4core_c2_cert
        (by decide) (by decide) 4 0x006f#16 0x4810#16 (by decide) (by decide) rfl rfl)
      bioIsJump32_4c2_v2 (by decide),
   stepCore_start_to_main_16 _ c sh e0 e1 0xad81#16 1616 ed4C3MainPc hnt hnp hpc
      (half3 h.2.2.2 0 0x1137#16 rfl) (startWord0 _ _ h.2.2.2 ed25519_4core_c3_cert)
      (half3 h.2.2.2 4 0xad81#16 rfl) bioIsJump16_4c3_v2 (by decide)⟩

/-! ## 4. Exact Finalized `4b-Ed` Protocol Sites (`ev0..ev9`, `MUL_A_FIFO_EV`, `G_neg`, `f_sign`) -/

/-- Exact `MUL_A_FIFO_EV` event-signalling instructions inside `fe_mul_a_fifo` (`.Lmul_pop2`)
on linked `ed25519_4core_c{0,1,3}` bytes:
- Core 0 @ `0x0582`: `mv x28, t0` (`0x8e16`, sets `ev4` = bit 4, mask 16),
- Core 1 @ `0x0584`: `mv x28, t0` (`0x8e16`, sets `ev5` = bit 5, mask 32),
- Core 3 @ `0x04a6`: `mv x28, t0` (`0x8e16`, sets `ev3` = bit 3, mask 8). -/
theorem ed25519_4core_mul_a_fifo_ev_exact (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (h : ed4ImemsLoaded sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    (c.pc = 0x0582#32 →
      stepCore ⟨0, by decide⟩ c sh env =
        ({ c with pc := 0x0584#32 },
         { sh with eventBits := sh.eventBits ||| c.regs.X5.extractLsb' 0 24 }, .stepped)) ∧
    (c.pc = 0x0584#32 →
      stepCore ⟨1, by decide⟩ c sh env =
        ({ c with pc := 0x0586#32 },
         { sh with eventBits := sh.eventBits ||| c.regs.X5.extractLsb' 0 24 }, .stepped)) ∧
    (c.pc = 0x04a6#32 →
      stepCore ⟨3, by decide⟩ c sh env =
        ({ c with pc := 0x04a8#32 },
         { sh with eventBits := sh.eventBits ||| c.regs.X5.extractLsb' 0 24 }, .stepped)) :=
  ⟨fun hpc => by
    have hs := stepCore_setEv_t0 ⟨0, by decide⟩ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half0 h.1 0x0582 0x8e16#16 rfl)
    rwa [hpc, show (0x0582#32 + 2#32) &&& ~~~1#32 = 0x0584#32 by decide] at hs,
   fun hpc => by
    have hs := stepCore_setEv_t0 ⟨1, by decide⟩ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half1 h.2.1 0x0584 0x8e16#16 rfl)
    rwa [hpc, show (0x0584#32 + 2#32) &&& ~~~1#32 = 0x0586#32 by decide] at hs,
   fun hpc => by
    have hs := stepCore_setEv_t0 ⟨3, by decide⟩ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half3 h.2.2.2 0x04a6 0x8e16#16 rfl)
    rwa [hpc, show (0x04a6#32 + 2#32) &&& ~~~1#32 = 0x04a8#32 by decide] at hs⟩

/-- Exact `wait_ev` subroutines on linked `ed25519_4core_c{0,2,3}` bytes (`c0_wait_ev` @ `0x0644`,
`c2_wait_ev` @ `0x0af0`, `c3_wait_ev` @ `0x0006`): each blocks with `.blocked .event` when the
awaited event bit is 0 and clears + returns to `ra` in 4 `BioCoreSteps` when set. -/
theorem ed25519_4core_wait_ev_subroutines_exact (cid : CoreId) (pc0 : BitVec 32)
    (c : BioCoreState) (sh : BioSharedState) (e0 e1 e2 e3 : BioCoreEnv)
    (h : ed4ImemsLoaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = pc0)
    (hsite : (cid = ⟨0, by decide⟩ ∧ pc0 = 0x0644#32) ∨
             (cid = ⟨2, by decide⟩ ∧ pc0 = 0x0af0#32) ∨
             (cid = ⟨3, by decide⟩ ∧ pc0 = 0x0006#32)) :
    let mask := c.regs.X10
    let c1 : BioCoreState := { c with pc := pc0 + 2#32, eventMask := mask }
    stepCore cid c sh e0 = (c1, sh, .stepped) ∧
    (mask ≠ 0#32 → (mask &&& sh.aggregatedEvents) = 0#32 →
      stepCore cid c1 sh e1 = (c1, sh, .blocked .event)) ∧
    ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
      BioCoreSteps cid 4 c sh
        { c with
          pc := c.regs.X1 &&& ~~~1#32
          regs := { c.regs with X11 := sh.aggregatedEvents }
          eventMask := mask }
        { sh with eventBits := sh.eventBits &&& ~~~(mask.extractLsb' 0 24) }) := by
  rcases hsite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact stepCore_waitEv_subroutine _ c sh e0 e1 e2 e3 0x0644#32 hnt hnp hpc (by decide)
      (half0 h.1 0x0644 0x8daa#16 rfl) (half0 h.1 0x0646 0x85fa#16 rfl)
      (half0 h.1 0x0648 0x8eaa#16 rfl) (half0 h.1 0x064a 0x8082#16 rfl)
  · exact stepCore_waitEv_subroutine _ c sh e0 e1 e2 e3 0x0af0#32 hnt hnp hpc (by decide)
      (half2 h.2.2.1 0x0af0 0x8daa#16 rfl) (half2 h.2.2.1 0x0af2 0x85fa#16 rfl)
      (half2 h.2.2.1 0x0af4 0x8eaa#16 rfl) (half2 h.2.2.1 0x0af6 0x8082#16 rfl)
  · exact stepCore_waitEv_subroutine _ c sh e0 e1 e2 e3 0x0006#32 hnt hnp hpc (by decide)
      (half3 h.2.2.2 0x0006 0x8daa#16 rfl) (half3 h.2.2.2 0x0008 0x85fa#16 rfl)
      (half3 h.2.2.2 0x000a 0x8eaa#16 rfl) (half3 h.2.2.2 0x000c 0x8082#16 rfl)

/-- Exact `4b-Ed` `pt_dbl` `G_neg` drain ordering on Core 1 & race-free `f_sign -> x19`
handoff between Core 3 (`0x075e: mv x19, a5`) and Core 2 (`0x0e22: mv a4, x19`), plus Phase 5
`ev2` completion signal (`0x0e92` on Core 2): -/
theorem ed25519_4core_gneg_drain_and_fsign_x19_exact (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (h : ed4ImemsLoaded sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    (c.pc = 0x0008#32 → (sh.fifos.get ⟨1, by decide⟩).readable = true →
      let (v, f') := (sh.fifos.get ⟨1, by decide⟩).pop
      stepCore ⟨1, by decide⟩ c sh env =
        ({ c with pc := 0x000a#32, regs := { c.regs with X14 := v } },
         { sh with fifos := sh.fifos.set ⟨1, by decide⟩ f' }, .stepped)) ∧
    (c.pc = 0x06f2#32 → (sh.fifos.get ⟨3, by decide⟩).writable = true →
      stepCore ⟨1, by decide⟩ c sh env =
        ({ c with pc := 0x06f4#32 },
         { sh with fifos :=
            sh.fifos.set ⟨3, by decide⟩ ((sh.fifos.get ⟨3, by decide⟩).push c.regs.X14) },
         .stepped)) ∧
    (c.pc = 0x075e#32 → (sh.fifos.get ⟨3, by decide⟩).writable = true →
      stepCore ⟨3, by decide⟩ c sh env =
        ({ c with pc := 0x0760#32 },
         { sh with fifos :=
            sh.fifos.set ⟨3, by decide⟩ ((sh.fifos.get ⟨3, by decide⟩).push c.regs.X15) },
         .stepped)) ∧
    (c.pc = 0x0e22#32 → (sh.fifos.get ⟨3, by decide⟩).readable = true →
      let (v, f') := (sh.fifos.get ⟨3, by decide⟩).pop
      stepCore ⟨2, by decide⟩ c sh env =
        ({ c with pc := 0x0e24#32, regs := { c.regs with X14 := v } },
         { sh with fifos := sh.fifos.set ⟨3, by decide⟩ f' }, .stepped)) ∧
    (c.pc = 0x0e92#32 →
      stepCore ⟨2, by decide⟩ c sh env =
        ({ c with pc := ed4C2ParkPc },
         { sh with eventBits := sh.eventBits ||| c.regs.X10.extractLsb' 0 24 }, .stepped)) :=
  ⟨fun hpc hr => by
    have hs := stepCore_popFifo_a4 ⟨1, by decide⟩ ⟨1, by decide⟩ c sh env hnt hnp
      (hpc ▸ by decide) hr (hpc ▸ half1 h.2.1 0x0008 0x8746#16 rfl)
    rwa [hpc, show (0x0008#32 + 2#32) &&& ~~~1#32 = 0x000a#32 by decide] at hs,
   fun hpc hw => by
    have hs := stepCore_pushFifo_a4 ⟨1, by decide⟩ ⟨3, by decide⟩ c sh env hnt hnp
      (hpc ▸ by decide) hw (hpc ▸ half1 h.2.1 0x06f2 0x89ba#16 rfl)
    rwa [hpc, show (0x06f2#32 + 2#32) &&& ~~~1#32 = 0x06f4#32 by decide] at hs,
   fun hpc hw => by
    have hs := stepCore_pushFifo3_a5 ⟨3, by decide⟩ c sh env hnt hnp
      (hpc ▸ by decide) hw (hpc ▸ half3 h.2.2.2 0x075e 0x89be#16 rfl)
    rwa [hpc, show (0x075e#32 + 2#32) &&& ~~~1#32 = 0x0760#32 by decide] at hs,
   fun hpc hr => by
    have hs := stepCore_popFifo_a4 ⟨2, by decide⟩ ⟨3, by decide⟩ c sh env hnt hnp
      (hpc ▸ by decide) hr (hpc ▸ half2 h.2.2.1 0x0e22 0x874e#16 rfl)
    rwa [hpc, show (0x0e22#32 + 2#32) &&& ~~~1#32 = 0x0e24#32 by decide] at hs,
   fun hpc => by
    have hs := stepCore_setEv_a0 ⟨2, by decide⟩ c sh env hnt hnp
      (hpc ▸ by decide) (hpc ▸ half2 h.2.2.1 0x0e92 0x8e2a#16 rfl)
    rwa [hpc, show (0x0e92#32 + 2#32) &&& ~~~1#32 = ed4C2ParkPc by decide] at hs⟩

/-- Exact termination sites on linked `ed25519_4core_c{0,1,2,3}` bytes:
Core 0 traps cleanly at `0x0762` (`0x0000#16`), while Cores 1 (`0x0760`), 2 (`0x0e94`), and
3 (`0x0764`) park indefinitely at `0xa001#16` (`c.j +0`) with zero state mutation. -/
theorem ed25519_4core_halt_and_park_exact (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (h : ed4ImemsLoaded sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    (c.pc = ed4C0HaltPc →
      stepCore ⟨0, by decide⟩ c sh env = ({ c with trapped := true }, sh, .trapped)) ∧
    (c.pc = ed4C1ParkPc → stepCore ⟨1, by decide⟩ c sh env = (c, sh, .stepped)) ∧
    (c.pc = ed4C2ParkPc → stepCore ⟨2, by decide⟩ c sh env = (c, sh, .stepped)) ∧
    (c.pc = ed4C3ParkPc → stepCore ⟨3, by decide⟩ c sh env = (c, sh, .stepped)) :=
  ⟨fun hpc => stepCore_haltTrap_zero _ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half0 h.1 0x0762 0x0000#16 rfl),
   fun hpc => stepCore_park_cJ_zero _ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half1 h.2.1 0x0760 0xa001#16 rfl),
   fun hpc => stepCore_park_cJ_zero _ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half2 h.2.2.1 0x0e94 0xa001#16 rfl),
   fun hpc => stepCore_park_cJ_zero _ c sh env hnt hnp (hpc ▸ by decide)
      (hpc ▸ half3 h.2.2.2 0x0764 0xa001#16 rfl)⟩

/-! ## 5. Quartz `qPicoRv32` Hardware Stream Lifts & Uniform-PC CT -/

/-- Quartz `qPicoRv32` hardware lift for Core 1, Core 2, and Core 3 parking loops
(`0x0760`, `0x0e94`, `0x0764`): lifts arbitrary `n`-step parked execution directly onto
fabricated `runPicoCoreStream` under arbitrary `BusLive` wait states. -/
theorem ed25519_4core_workers_qPicoRv32_park_lift (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (sh : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool)
    (t0 n : Nat) (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core sh)
    (h : ed4ImemsLoaded sh) (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hnoq : NoQuantaRdAt cid sh (core.pc + 2#32))
    (hcid : (cid = ⟨1, by decide⟩ ∧ core.pc = ed4C1ParkPc) ∨
            (cid = ⟨2, by decide⟩ ∧ core.pc = ed4C2ParkPc) ∨
            (cid = ⟨3, by decide⟩ ∧ core.pc = ed4C3ParkPc)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream cid q sh envs readys t0 K = (q', sh) ∧
      CoreBoundaryRel cid q' core sh := by
  rcases hcid with ⟨rfl, hpc⟩ | ⟨rfl, hpc⟩ | ⟨rfl, hpc⟩
  · exact qPicoRv32_park_cJ_zero_lift _ q core sh envs readys t0 n hlive hrel
      hnt hnp (hpc ▸ by decide) (hpc ▸ half1 h.2.1 0x0760 0xa001#16 rfl) hnoq
  · exact qPicoRv32_park_cJ_zero_lift _ q core sh envs readys t0 n hlive hrel
      hnt hnp (hpc ▸ by decide) (hpc ▸ half2 h.2.2.1 0x0e94 0xa001#16 rfl) hnoq
  · exact qPicoRv32_park_cJ_zero_lift _ q core sh envs readys t0 n hlive hrel
      hnt hnp (hpc ▸ by decide) (hpc ▸ half3 h.2.2.2 0x0764 0xa001#16 rfl) hnoq

/-- Per-core Uniform-PC Constant-Time property for all 4 Phase-A `ed25519_4core_c*` binaries:
boot (`_start -> main`) produces an identical `corePcTrace = [0#32, 4#32]` regardless of
arbitrary initial register contents or secret FIFO payloads. -/
theorem ed25519_4core_uniform_pc_ct (cid : CoreId) (c1 c2 : BioCoreState)
    (sh1 sh2 : BioSharedState) (e0 e1 : BioCoreEnv)
    (h1 : ed4ImemsLoaded sh1) (h2 : ed4ImemsLoaded sh2)
    (hnt1 : c1.trapped = false) (hnp1 : c1.pendingWb = none) (hpc1 : c1.pc = 0#32)
    (hnt2 : c2.trapped = false) (hnp2 : c2.pendingWb = none) (hpc2 : c2.pc = 0#32) :
    corePcTrace cid c1 sh1 [e0, e1] = corePcTrace cid c2 sh2 [e0, e1] ∧
    corePcTrace cid c1 sh1 [e0, e1] = [0#32, 4#32] := by
  have hboot : ∀ c sh (h : ed4ImemsLoaded sh) (hnt : c.trapped = false)
      (hnp : c.pendingWb = none) (hpc : c.pc = 0#32),
      corePcTrace cid c sh [e0, e1] = [0#32, 4#32] := fun c sh h hnt hnp hpc => by
    have hst : stepCore cid c sh e0 =
        ({ c with pc := 4#32, regs := { c.regs with X2 := 0x1000#32 } }, sh, .stepped) := by
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ =>
        exact stepCore_start_lui_sp1 _ c sh e0 hnt hnp hpc (half0 h.1 0 0x1137#16 rfl)
          (startWord0 _ _ h.1 ed25519_4core_c0_cert)
      | 1, _ =>
        exact stepCore_start_lui_sp1 _ c sh e0 hnt hnp hpc (half1 h.2.1 0 0x1137#16 rfl)
          (startWord0 _ _ h.2.1 ed25519_4core_c1_cert)
      | 2, _ =>
        exact stepCore_start_lui_sp1 _ c sh e0 hnt hnp hpc (half2 h.2.2.1 0 0x1137#16 rfl)
          (startWord0 _ _ h.2.2.1 ed25519_4core_c2_cert)
      | 3, _ =>
        exact stepCore_start_lui_sp1 _ c sh e0 hnt hnp hpc (half3 h.2.2.2 0 0x1137#16 rfl)
          (startWord0 _ _ h.2.2.2 ed25519_4core_c3_cert)
    simp only [corePcTrace, hst, hpc]
  have hp1 := hboot c1 sh1 h1 hnt1 hnp1 hpc1
  have hp2 := hboot c2 sh2 h2 hnt2 hnp2 hpc2
  exact ⟨hp1.trans hp2.symm, hp1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi
