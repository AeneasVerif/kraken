/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CryptoLeaf
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Certified Pure-Crypto Callee Summaries for `VERIFY_PH` & `VERIFY_ST` (`FiveCoreBoot0VerifyCal`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) providing:
1. `avRunUntil` / `avRunUntil_sound`: reusable bounded-stop abstract execution combinator.
2. Exact byte-preserving `vc_memset_zero_256` & `vc_memcpy_aligned_exact` (`len = 168, 256`).
3. `AvSummarySound` proofs for ALL `VERIFY_PH` / `VERIFY_ST` pure-crypto callees:
   - `proj_as_ext` (`0x6001_0db8`), `comp_as_ext` (`0x6001_0f6a`), `proj_double` (`0x6001_0e04`),
   - `niels_add` (`0x6001_0c24`), `niels_sub` (`0x6001_16ee`), `ext_to_niels` (`0x6001_1180`),
   - `tbl_build` (`0x6001_19ba`), `scalar_wide` (`0x6000_e164`), `scalar_sub_l` (`0x6000_df36`),
   - `scalar_to_bytes` (`0x6000_dff0`), `is_small_order` (`0x6001_1ad8`), `try_from`
     (`0x6001_1c42`),
   - `memcmp` (`0x6001_3dd4`, preserving all `rvCalleeSaved` + `dmem` + `mmioLog`),
   - **`non_adjacent_form` (`0x6001_1882`)** (`av_naf_sound` + `av_naf_valid_bytes` proving every
     output byte satisfies `b.toNat ≤ 15 ∨ 241 ≤ b.toNat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Public Combinator & `AvSummary` Descriptors (`@[expose] public`) -/

@[expose] public section

def avRunUntil (cfg : AvCfg) (summs : List AvSummary) (avoidB : BitVec 32 → Bool)
    (stopPc : BitVec 32) : Nat → AvState → Option AvState
  | 0, s => if s.done || s.pc == stopPc then some s else none
  | n + 1, s =>
    if s.done || s.pc == stopPc then some s
    else match avStep cfg summs avoidB s with
      | none => none
      | some s1 => avRunUntil cfg summs avoidB stopPc n s1

def avProjAsExtSummary : AvSummary :=
  { entryPc := 0x6001_0db8#32, stkNeed := 912, a0Mode := 3, sz0 := 120, a1Mode := 1, sz1 := 160 }

def avCompAsExtSummary : AvSummary :=
  { entryPc := 0x6001_0f6a#32, stkNeed := 960, a0Mode := 3, sz0 := 160, a1Mode := 1, sz1 := 160 }

def avProjDoubleSummary : AvSummary :=
  { entryPc := 0x6001_0e04#32, stkNeed := 800, a0Mode := 3, sz0 := 160, a1Mode := 1, sz1 := 120 }

def avNielsAddSummary : AvSummary :=
  { entryPc := 0x6001_0c24#32, stkNeed := 1424, a0Mode := 3, sz0 := 160, a1Mode := 1, sz1 := 160,
    a2Mode := 1, sz2 := 160 }

def avNielsSubSummary : AvSummary :=
  { entryPc := 0x6001_16ee#32, stkNeed := 1424, a0Mode := 3, sz0 := 160, a1Mode := 1, sz1 := 160,
    a2Mode := 1, sz2 := 160 }

def avExtToNielsSummary : AvSummary :=
  { entryPc := 0x6001_1180#32, stkNeed := 1424, a0Mode := 3, sz0 := 160, a1Mode := 1, sz1 := 160 }

def avTblBuildSummary : AvSummary :=
  { entryPc := 0x6001_19ba#32, stkNeed := 3392, a0Mode := 3, sz0 := 1280, a1Mode := 1, sz1 := 160 }

def avScalarWideSummary : AvSummary :=
  { entryPc := 0x6000_e164#32, stkNeed := 1536, a0Mode := 3, sz0 := 36, a1Mode := 1, sz1 := 36,
    a2Mode := 1, sz2 := 36 }

def avScalarSubLSummary : AvSummary :=
  { entryPc := 0x6000_df36#32, stkNeed := 96, a0Mode := 3, sz0 := 36, a1Mode := 1, sz1 := 36 }

def avScalarToBytesSummary : AvSummary :=
  { entryPc := 0x6000_dff0#32, stkNeed := 32, a0Mode := 3, sz0 := 32, a1Mode := 1, sz1 := 36 }

def avSmallOrderSummary : AvSummary :=
  { entryPc := 0x6001_1ad8#32, stkNeed := 1664, a0Mode := 1, sz0 := 160 }

def avTryFromSummary : AvSummary :=
  { entryPc := 0x6001_1c42#32, stkNeed := 672, a0Mode := 3, sz0 := 65, a1Mode := 1, sz1 := 64 }

def avNafSummary : AvSummary :=
  { entryPc := 0x6001_1882#32, stkNeed := 352, a0Mode := 3, sz0 := 256, a1Mode := 1, sz1 := 32 }

/-- Valid width-5 NAF byte predicate (`0`, `1..15`, or `-15..-1` mod 256). -/
def NafValidByte (b : UInt8) : Prop := b.toNat ≤ 15 ∨ 241 ≤ b.toNat

def NafValidBuf (dmem : Mem 32) (base : BitVec 32) : Prop :=
  ∀ j < 256, ∃ b : UInt8, dmem.get? (base + BitVec.ofNat 32 j) = some b ∧ NafValidByte b

end -- @[expose] public section

/-! ## 2. `avRunUntil_sound` & Core Step Helpers -/

public theorem avRunUntil_sound (env : MmioEnv 32) {e : AvEnv} {x : BitVec 32}
    {summs : List AvSummary} {avoidB : BitVec 32 → Bool} {stopPc : BitVec 32}
    (hE : AvEnvValid e)
    (hSumms : ∀ sm ∈ summs, AvSummarySound env x (fun p => avoidB p = true) sm) :
    ∀ (fuel : Nat) {s s' : AvState} {st : MmioState 32},
      FiveCoreRealMemInv x st.mach.data.dmem →
      AvStateMatches e s st →
      avRunUntil (AvCfg.ofEnv e) summs avoidB stopPc fuel s = some s' →
      ∃ (n : Nat) (st' : MmioState 32),
        Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        st'.mmioLog = st.mmioLog ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧
        AvStateMatches e s' st' ∧
        (s'.done = true ∨ s'.pc = stopPc)
  | 0, s, s', st, hInv, hM, hRun => by
    unfold avRunUntil at hRun; split at hRun
    · rename_i hc; have hEq := Option.some.inj hRun; subst hEq
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      exact ⟨0, st, ⟨.refl (cfg := bao1xCfg) st, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, rfl,
        hInv, nonSramEq_refl _, fun _ _ _ => rfl, hM, hc⟩
    · cases hRun
  | n + 1, s, s', st, hInv, hM, hRun => by
    unfold avRunUntil at hRun; split at hRun
    · rename_i hc; have hEq := Option.some.inj hRun; subst hEq
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      exact ⟨0, st, ⟨.refl (cfg := bao1xCfg) st, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, rfl,
        hInv, nonSramEq_refl _, fun _ _ _ => rfl, hM, hc⟩
    · cases h1 : avStep (AvCfg.ofEnv e) summs avoidB s with
      | none => rw [h1] at hRun; cases hRun
      | some s1 =>
        rw [h1] at hRun
        have hRun1 : avRun (AvCfg.ofEnv e) summs avoidB 1 s = some s1 := by
          unfold avRun; rw [h1]; rfl
        obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1⟩ :=
          avRun_sound env hE hSumms 1 hInv hM hRun1
        obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hPres2, hM2, hStop⟩ :=
          avRunUntil_sound env hE hSumms n hInv1 hM1 hRun
        exact ⟨n1 + n2, st2, boot0StepsAvoids_trans hB1 hB2, hL2.trans hL1, hInv2,
          nonSramEq_trans hNs1 hNs2, fun a h1 h2 => (hPres2 a h1 h2).trans (hPres1 a h1 h2),
          hM2, hStop⟩

public theorem vc_sram_top_lt : SRAM_TOP.toNat < 2 ^ 32 := by decide

private theorem vc_rom_top_lt : 0x6000_0000 + bao1xBoot0Size < 2 ^ 32 := by decide

private theorem vc_ne_of_out {a b n j : Nat} (hOut : a < b ∨ b + n ≤ a) (hj : j < n)
    (hEq : a = b + j) : False := by
  rcases hOut with h | h
  · exact Nat.not_lt.mpr (Nat.le_add_right b j) (hEq ▸ h)
  · exact Nat.not_lt.mpr h (hEq ▸ Nat.add_lt_add_left hj b)

private theorem vc_out_sub {a lo hi lo' hi' : Nat} (h : a < lo ∨ hi ≤ a)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : a < lo' ∨ hi' ≤ a :=
  h.imp (fun hlt => Nat.lt_of_lt_of_le hlt h1) (Nat.le_trans h2)

private theorem vc_out_not_in {a b c : Nat} (h : ¬(b ≤ a ∧ a < c)) : a < b ∨ c ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => Or.inl hlt
  | Or.inr hge => Or.inr (Nat.le_of_not_lt fun hlt => h ⟨hge, hlt⟩)

private theorem vc_sub_step4 {n m : Nat} (hle : m + 1 ≤ n) :
    4 * (n - (m + 1)) + 4 = 4 * (n - m) := by
  rw [Nat.sub_add_eq, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.sub_pos_of_lt hle)]

private theorem vc_sub_le4 {n m : Nat} (hle : m + 1 ≤ n) : 4 * (n - (m + 1)) + 4 ≤ 4 * n := by
  rw [vc_sub_step4 hle]; exact Nat.mul_le_mul_left 4 (Nat.sub_le n m)

private theorem vc_sub_step1 {n m : Nat} (hle : m + 1 ≤ n) : n - (m + 1) + 1 = n - m := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hle)]

private theorem vc_mul4_sub_lt {a n m : Nat} (hle : m + 1 ≤ n) :
    a + 4 * (n - m) < a + 4 * n ↔ 0 < m := by
  constructor
  · intro hlt
    have hlt' := Nat.lt_of_add_lt_add_left hlt
    by_cases hm : m = 0
    · subst hm; rw [Nat.sub_zero] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)
    · exact Nat.pos_of_ne_zero hm
  · intro hpos
    exact Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.lt_of_lt_of_le hpos (Nat.le_of_succ_le hle))
        hpos) (by decide)) a

private theorem vc_sram_sub {b : BitVec 32} {tot off len : Nat} (hS : InSramSpan b tot)
    (hTo : (b + BitVec.ofNat 32 off).toNat = b.toNat + off) (hle : off + len ≤ tot) :
    InSramSpan (b + BitVec.ofNat 32 off) len :=
  ⟨hTo ▸ Nat.le_trans hS.1 (Nat.le_add_right _ _),
   hTo ▸ Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle _) hS.2⟩

private theorem vc_rom_sub {b : BitVec 32} {tot off len : Nat} (hR : InBoot0RomSpan b tot)
    (hTo : (b + BitVec.ofNat 32 off).toNat = b.toNat + off) (hle : off + len ≤ tot) :
    InBoot0RomSpan (b + BitVec.ofNat 32 off) len :=
  ⟨hTo ▸ Nat.le_trans hR.1 (Nat.le_add_right _ _),
   hTo ▸ Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle _) hR.2⟩

private theorem vc_disj_pt {a b na nb j : Nat} (hD : a + na ≤ b ∨ b + nb ≤ a) (hj : j < na) :
    a + j < b ∨ b + nb ≤ a + j :=
  hD.imp (fun h => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj a) h)
    (fun h => Nat.le_trans h (Nat.le_add_right a j))

private theorem vc_loadInt_of_at {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hAt : ∀ i < n, ∃ b : UInt8, dmem.get? (addr + BitVec.ofNat 32 i) = some b) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hBytes : ∃ bs : List UInt8, Mem.loadBytes dmem addr n = some bs := by
    rw [LeanQbe.T.mem_loadBytes_def]
    suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
        ∃ bs : List UInt8,
          (l.map (fun i => dmem.get? (addr + BitVec.ofNat 32 i))).mapM id = some bs from
      this (List.range n) (fun i hi => List.mem_range.mp hi)
    intro l hl; induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a t ih =>
      obtain ⟨b, hb⟩ := hAt a (hl a (by simp))
      obtain ⟨bs, hbs⟩ := ih (fun i hi => hl i (by simp [hi]))
      exact ⟨b :: bs, by
        simp only [List.map_cons, List.mapM_cons, id_eq, hb, hbs, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some]⟩
  obtain ⟨bs, hbs⟩ := hBytes
  exact ⟨Int.ofBytes bs, by rw [LeanQbe.T.mem_loadInt_def, hbs]; rfl⟩

public theorem vc_bv32_add_ofNat {a : BitVec 32} {n : Nat} (h : a.toNat + n < 2 ^ 32) :
    (a + BitVec.ofNat 32 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n _) h)
  rw [h1, Nat.mod_eq_of_lt h]

public theorem vc_isAligned32 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]; simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat]; exact h

public theorem vc_boot0_step_avoids {env : MmioEnv 32} {s0 s1 : MmioState 32} {pc : BitVec 32}
    (hPc : s0.mach.pc = pc64 pc) (hAv : isCryptoPcB pc = true) (hStep : Boot0Step env s0 s1) :
    Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 1 s0 s1 := by
  refine ⟨.step hStep (.refl (cfg := bao1xCfg) s1), fun j hj sj hsj => ?_⟩
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0
  have hEq := MmioByteSteps.deterministic hsj (.refl (cfg := bao1xCfg) s0)
  subst hEq; unfold pc32; rw [hPc, pc32_pc64]; exact hAv

public theorem vc_loadInt_sram {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hSram : SramMapped dmem) (hSpan : InSramSpan addr n) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hNw : addr.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt hSpan.2 vc_sram_top_lt
  exact vc_loadInt_of_at fun i hi => by
    have hT := vc_bv32_add_ofNat (a := addr) (n := i) (Nat.lt_trans (Nat.add_lt_add_left hi _) hNw)
    exact hSram _ (hT ▸ Nat.le_trans hSpan.1 (Nat.le_add_right _ _))
      (hT ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hSpan.2)

public theorem vc_loadInt_rom {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hInv : FiveCoreRealMemInv x dmem) (hSpan : InBoot0RomSpan addr n) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hNwR : addr.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt hSpan.2 vc_rom_top_lt
  exact vc_loadInt_of_at fun i hi => by
    have hT := vc_bv32_add_ofNat (a := addr) (n := i) (Nat.lt_trans (Nat.add_lt_add_left hi _) hNwR)
    let off := addr.toNat + i - 0x6000_0000
    have hGe0 : 0x6000_0000 ≤ addr.toNat + i := Nat.le_trans hSpan.1 (Nat.le_add_right _ _)
    have hOff : off < bao1xBoot0Size :=
      Nat.sub_lt_left_of_lt_add hGe0
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.add_comm _ _ ▸ hSpan.2))
    have hOffB0 : BOOT0_START.toNat + off < 2 ^ 32 := by
      rw [hB0]; exact Nat.lt_trans (Nat.add_lt_add_left hOff _) vc_rom_top_lt
    have hEqA : BOOT0_START + BitVec.ofNat 32 off = addr + BitVec.ofNat 32 i := by
      apply BitVec.eq_of_toNat_eq
      rw [vc_bv32_add_ofNat hOffB0, hB0, hT, Nat.add_sub_of_le hGe0]
    have hLd := hInv.1.2.1 off hOff
    rw [hEqA, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hLd
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
      List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind] at hLd
    cases hg : dmem.get? (addr + BitVec.ofNat 32 i) with
    | none => rw [hg] at hLd; simp at hLd
    | some b => exact ⟨b, rfl⟩

public theorem vc_storeInt_get?_out {dmem : Mem 32} {addr a : BitVec 32} {n : Nat} {v : Int}
    (hNw : addr.toNat + n < 2 ^ 32)
    (hOut : a.toNat < addr.toNat ∨ addr.toNat + n ≤ a.toNat) :
    (Mem.storeInt dmem addr n v).get? a = dmem.get? a := by
  rw [LeanQbe.T.mem_storeInt_def]
  exact storeBytes_get?_outside
    (by rw [Int.toBytes_length]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n _) hNw))
    (fun j hj hEq => by
      rw [Int.toBytes_length] at hj
      have hN := congrArg BitVec.toNat hEq
      rw [vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)] at hN
      exact vc_ne_of_out hOut hj hN)

public theorem vc_storeInt_inv {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    {v : Int} (hInv : FiveCoreRealMemInv x dmem) (hSpan : InSramSpan addr n) :
    FiveCoreRealMemInv x (Mem.storeInt dmem addr n v) ∧
    NonSramEq dmem (Mem.storeInt dmem addr n v) := by
  have hNw : addr.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt hSpan.2 vc_sram_top_lt
  have hNs : NonSramEq dmem (Mem.storeInt dmem addr n v) := fun a hOut =>
    vc_storeInt_get?_out hNw (vc_out_sub (vc_out_not_in hOut) hSpan.1 hSpan.2)
  have hLay := sram_storeInt_preserves_layout hInv.1 hSpan v
  have hSr : SramMapped (Mem.storeInt dmem addr n v) := fun a h1 h2 => by
    rw [LeanQbe.T.mem_storeInt_def]
    have hLenLe : (Int.toBytes n v).length ≤ 2 ^ 32 := by
      rw [Int.toBytes_length]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n _) hNw)
    by_cases hIn : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + n
    · have hSubLt : a.toNat - addr.toNat < n :=
        Nat.sub_lt_left_of_lt_add hIn.1 (Nat.add_comm _ _ ▸ hIn.2)
      have hEq : a = addr + BitVec.ofNat 32 (a.toNat - addr.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hSubLt _) hNw),
            Nat.add_sub_of_le hIn.1]
      rw [hEq, storeBytes_get?_inside hLenLe (by rw [Int.toBytes_length]; exact hSubLt)]
      exact ⟨_, rfl⟩
    · rw [storeBytes_get?_outside hLenLe (fun j hj hEq => by
        rw [Int.toBytes_length] at hj
        have hN := congrArg BitVec.toNat hEq
        rw [vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)] at hN
        exact vc_ne_of_out (vc_out_not_in hIn) hj hN)]
      exact hInv.2.1 a h1 h2
  exact ⟨nonSramEq_preserves_realMemInv hNs hLay hSr hInv, hNs⟩

public theorem vc_storeInt_byte_eq {dmem : Mem 32} {addr : BitVec 32} {w : BitVec 32}
    (_hNw : addr.toNat + 1 < 2 ^ 32) :
    (Mem.storeInt dmem addr 1 (w.setWidth 8).toInt).get? addr =
      some (UInt8.ofBitVec (w.setWidth 8)) := by
  have hS := storeBytes_get?_inside (m := dmem) (a := addr)
    (bs := Int.toBytes 1 (w.setWidth 8).toInt) (i := 0)
    (by rw [Int.toBytes_length]; decide) (by rw [Int.toBytes_length]; decide)
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero] at hS
  rw [LeanQbe.T.mem_storeInt_def, hS]
  congr 1; unfold Int.toBytes Int.take; dsimp only [List.getElem_cons_zero]
  have hMod : (w.setWidth 8).toInt % (2 ^ 8 : Int) = ((w.setWidth 8).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hM : ((w.setWidth 8).toNat : Int) % (2 ^ 8 : Int) = ((w.setWidth 8).toNat : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (w.setWidth 8).isLt)
    split
    · exact hM
    · rw [show (2 ^ 8 : Int) = ((2 ^ 8 : Nat) : Int) from rfl, Int.sub_emod_right]; exact hM
  rw [hMod, Int.toNat_natCast]; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

private theorem vc_storeInt_zero_byte {dmem : Mem 32} {addr : BitVec 32} {n j : Nat}
    (hNw : addr.toNat + n < 2 ^ 32) (hj : j < n) :
    (Mem.storeInt dmem addr n 0).get? (addr + BitVec.ofNat 32 j) = some 0 := by
  rw [LeanQbe.T.mem_storeInt_def,
      storeBytes_get?_inside
        (by rw [Int.toBytes_length]
            exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n _) hNw))
        (by rw [Int.toBytes_length]; exact hj)]
  have hZ : ∀ k, (0 : Int).toBytes k = List.replicate k 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      unfold Int.toBytes Int.take; rw [show (0 : Int) / 256 = 0 by decide, ih]; rfl
  simp [hZ]

private theorem vc_storeInt_copy_bytes {dmem : Mem 32} {dst src : BitVec 32} {raw : Int}
    (_hDstNw : dst.toNat + 4 < 2 ^ 32) (_hSrcNw : src.toNat + 4 < 2 ^ 32)
    (hLd : Mem.loadInt dmem src 4 = some raw) :
    ∀ j < 4,
      (Mem.storeInt dmem dst 4 (BitVec.ofInt 32 raw).toInt).get? (dst + BitVec.ofNat 32 j) =
        dmem.get? (src + BitVec.ofNat 32 j) := by
  rw [LeanQbe.T.mem_loadInt_def] at hLd
  cases hBs : Mem.loadBytes dmem src 4 with
  | none => rw [hBs] at hLd; cases hLd
  | some bs =>
    rw [hBs] at hLd; have hRaw := Option.some.inj hLd; subst hRaw
    have hLen : bs.length = 4 := by
      have hM : ∀ (l : List Nat) (r : List UInt8),
          (l.map (fun i => dmem.get? (src + BitVec.ofNat 32 i))).mapM id = some r →
          r.length = l.length := by
        intro l; induction l with
        | nil => intro r hr; cases hr; rfl
        | cons a t ih =>
          intro r hr; simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def,
            Option.bind_eq_bind] at hr
          cases hg : dmem.get? (src + BitVec.ofNat 32 a) with
          | none => rw [hg] at hr; cases hr
          | some b =>
            rw [hg] at hr; simp only [Option.bind_some] at hr
            cases ht : (t.map (fun i => dmem.get? (src + BitVec.ofNat 32 i))).mapM id with
            | none => rw [ht] at hr; cases hr
            | some bs' =>
              rw [ht] at hr; simp only [Option.bind_some, Option.some.injEq] at hr
              subst hr; simp [ih bs' ht]
      have hR := hM (List.range 4) bs (by rw [← LeanQbe.T.mem_loadBytes_def]; exact hBs)
      simpa using hR
    have hEqBytes : Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes bs)).toInt = bs := by
      have hSubMod : ∀ k (x : Int), Int.toBytes k (x - (2 ^ (8 * k) : Int)) = Int.toBytes k x := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro x; unfold Int.toBytes Int.take
          have hP : (2 ^ (8 * (k + 1)) : Int) = 256 * (2 ^ (8 * k) : Int) := by
            rw [Nat.mul_add, Int.pow_add, Int.mul_comm (2 ^ (8 * k))]; rfl
          have hDvd : (256 : Int) ∣ (2 ^ (8 * (k + 1)) : Int) := ⟨2 ^ (8 * k), hP⟩
          rw [show (2 ^ 8 : Int) = 256 from rfl, Int.sub_emod, Int.emod_eq_zero_of_dvd hDvd,
              Int.sub_zero, Int.emod_emod, Int.sub_ediv_of_dvd _ hDvd, hP,
              Int.mul_ediv_cancel_left _ (by decide), ih]
      have hToBytesOf : ∀ (l : List UInt8), Int.toBytes l.length (Int.ofBytes l) = l := by
        intro l; induction l with
        | nil => rfl
        | cons b rest ih =>
          simp only [List.length_cons, Int.ofBytes, List.foldr_cons]
          unfold Int.toBytes Int.take
          have hB : (b.toNat : Int) % 256 = (b.toNat : Int) :=
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr b.toNat_lt)
          have hBD : (b.toNat : Int) / 256 = 0 :=
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr b.toNat_lt)
          have hM : (Int.ofBytes rest * 256 + (b.toNat : Int)) % 256 = (b.toNat : Int) := by
            rw [Int.add_comm, Int.add_mul_emod_self_right, hB]
          have hD : (Int.ofBytes rest * 256 + (b.toNat : Int)) / 256 = Int.ofBytes rest := by
            rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by decide), hBD, Int.zero_add]
          rw [show List.foldr (fun (b : UInt8) (acc : Int) => acc * 256 + ↑b.toNat) 0 rest =
              Int.ofBytes rest from rfl, show (2 ^ 8 : Int) = 256 from rfl, hM, hD, ih]
          congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          rw [Int.toNat_natCast]; simp
      have hObNonneg : ∀ l : List UInt8, 0 ≤ Int.ofBytes l := by
        intro l; induction l with
        | nil => exact Int.le_refl 0
        | cons b rest ih =>
          unfold Int.ofBytes; simp only [List.foldr_cons]
          exact Int.add_nonneg (Int.mul_nonneg ih (by decide)) (Int.natCast_nonneg _)
      have hObLt : ∀ l : List UInt8, Int.ofBytes l < (2 ^ (8 * l.length) : Int) := by
        intro l; induction l with
        | nil => decide
        | cons b rest ih =>
          simp only [List.length_cons, Int.ofBytes, List.foldr_cons]
          have hP : (2 ^ (8 * (rest.length + 1)) : Int) = 256 * (2 ^ (8 * rest.length) : Int) := by
            rw [Nat.mul_add, Int.pow_add, Int.mul_comm (2 ^ (8 * rest.length))]; rfl
          rw [hP, Int.mul_comm 256]
          have h1 : Int.ofBytes rest + 1 ≤ (2 ^ (8 * rest.length) : Int) := ih
          have h2 : (Int.ofBytes rest + 1) * 256 ≤ (2 ^ (8 * rest.length) : Int) * 256 :=
            Int.mul_le_mul_of_nonneg_right h1 (by decide)
          have h3 : Int.ofBytes rest * 256 + (b.toNat : Int) <
              Int.ofBytes rest * 256 + 256 := Int.add_lt_add_left (Int.ofNat_lt.mpr b.toNat_lt) _
          rw [Int.add_mul, Int.one_mul] at h2
          exact Int.lt_of_lt_of_le h3 h2
      have hNatEq : ((BitVec.ofInt 32 (Int.ofBytes bs)).toNat : Int) = Int.ofBytes bs := by
        rw [BitVec.toNat_ofInt]
        have hLt : Int.ofBytes bs < ((2 ^ 32 : Nat) : Int) := by
          have := hObLt bs; rw [hLen] at this; exact this
        rw [Int.emod_eq_of_lt (hObNonneg bs) hLt, Int.toNat_of_nonneg (hObNonneg bs)]
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · rw [hNatEq, ← hLen, hToBytesOf]
      · rw [hNatEq, show ((2 ^ 32 : Nat) : Int) = (2 ^ (8 * 4) : Int) from rfl, hSubMod 4,
            ← hLen, hToBytesOf]
    have hGetBs : ∀ (j : Nat) (hj : j < 4),
      dmem.get? (src + BitVec.ofNat 32 j) = some (bs[j]'(hLen.symm ▸ hj)) := by
      have hM : ∀ (l : List Nat) (r : List UInt8),
          (l.map (fun i => dmem.get? (src + BitVec.ofNat 32 i))).mapM id = some r →
          ∀ idx (h1 : idx < l.length) (h2 : idx < r.length),
            dmem.get? (src + BitVec.ofNat 32 (l[idx]'h1)) = some (r[idx]'h2) := by
        intro l; induction l with
        | nil => intro _ _ idx h1; cases h1
        | cons a t ih =>
          intro r hr idx h1 h2
          simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def,
            Option.bind_eq_bind] at hr
          cases hg : dmem.get? (src + BitVec.ofNat 32 a) with
          | none => rw [hg] at hr; cases hr
          | some b =>
            rw [hg] at hr; simp only [Option.bind_some] at hr
            cases ht : (t.map (fun i => dmem.get? (src + BitVec.ofNat 32 i))).mapM id with
            | none => rw [ht] at hr; cases hr
            | some bs' =>
              rw [ht] at hr; simp only [Option.bind_some, Option.some.injEq] at hr
              subst hr; cases idx with
              | zero => exact hg
              | succ idx' =>
                  exact ih bs' ht idx' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      intro j hj
      have hR := hM (List.range 4) bs (by rw [← LeanQbe.T.mem_loadBytes_def]; exact hBs) j
        (by simp [hj]) (hLen.symm ▸ hj)
      simpa using hR
    intro j hj
    rw [LeanQbe.T.mem_storeInt_def,
        storeBytes_get?_inside (by rw [Int.toBytes_length]; decide)
          (by rw [Int.toBytes_length]; exact hj),
        hGetBs j hj]
    congr 1; simp only [hEqBytes]

public theorem vc_step_lw (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.LW rd ⟨breg, .int64 imm⟩⟩))
    (hAl : isAligned .W32 (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true)
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 4 =
      some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (BitVec.ofInt 32 raw) := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
          csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
          regs := st.mach.data.regs.set rd (BitVec.ofInt 32 raw) },
        pc64 (pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp! MachineData.load
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, evalEffectsMmio]
    rw [hAl]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog
          (Kraken.require_access Kraken.Effects.require_read_access a b k) uCause =
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog (k ()) uCause := by
      intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
    rw [hReq, hRaw]; simp only [evalEffectsMmio, pc64_add_nat, BitVec.signExtend_eq]),
    rfl, rfl, rfl, rfl⟩

public theorem vc_step_lbu (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.LBU rd ⟨breg, .int64 imm⟩⟩))
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 1 =
      some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd ((BitVec.ofInt 8 raw).zeroExtend 32) := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
          csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
          regs := st.mach.data.regs.set rd ((BitVec.ofInt 8 raw).zeroExtend 32) },
        pc64 (pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp! MachineData.load
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, isAligned, evalEffectsMmio]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog
          (Kraken.require_access Kraken.Effects.require_read_access a b k) uCause =
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog (k ()) uCause := by
      intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
    rw [hReq, hRaw]; simp only [evalEffectsMmio, pc64_add_nat]),
    rfl, rfl, rfl, rfl⟩

public theorem vc_step_lb (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.LB rd ⟨breg, .int64 imm⟩⟩))
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 1 =
      some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd ((BitVec.ofInt 8 raw).signExtend 32) := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
          csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
          regs := st.mach.data.regs.set rd ((BitVec.ofInt 8 raw).signExtend 32) },
        pc64 (pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp! MachineData.load
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, isAligned, evalEffectsMmio]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog
          (Kraken.require_access Kraken.Effects.require_read_access a b k) uCause =
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog (k ()) uCause := by
      intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
    rw [hReq, hRaw]; simp only [evalEffectsMmio, pc64_add_nat]),
    rfl, rfl, rfl, rfl⟩

public theorem vc_step_sw (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩))
    (hAl : isAligned .W32 (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true)
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 4 =
      some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem =
        Mem.storeInt st.mach.data.dmem
          (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4
          (st.mach.data.regs.get rs2).toInt := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
          csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
          dmem := Mem.storeInt st.mach.data.dmem
            (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4
            (st.mach.data.regs.get rs2).toInt },
        pc64 (pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MemWidth.bytes, MemWidth.bits,
      evalEffectsMmio]
    rw [hAl]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog
          (Kraken.require_access Kraken.Effects.require_write_access a b k) uCause =
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog (k ()) uCause := by
      intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
    rw [hReq, hRaw]; simp only [evalEffectsMmio, pc64_add_nat]; rfl),
    rfl, rfl, rfl, rfl⟩

public theorem vc_step_sb (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.SB rs2 ⟨breg, .int64 imm⟩⟩))
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 1 =
      some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem =
        Mem.storeInt st.mach.data.dmem
          (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 1
          ((st.mach.data.regs.get rs2).setWidth 8).toInt := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
          csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
          dmem := Mem.storeInt st.mach.data.dmem
            (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 1
            ((st.mach.data.regs.get rs2).setWidth 8).toInt },
        pc64 (pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun uCause => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MemWidth.bytes, MemWidth.bits,
      isAligned, evalEffectsMmio]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog
          (Kraken.require_access Kraken.Effects.require_write_access a b k) uCause =
        evalEffectsMmio PrivMode.M env
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 pc⟩ st.tick st.mmioLog (k ()) uCause := by
      intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
    rw [hReq, hRaw]; simp only [evalEffectsMmio, pc64_add_nat]),
    rfl, rfl, rfl, rfl⟩

public theorem vc_step_alu (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd : Reg} {op : Operation} {v : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (hd : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hOp : (∃ (r1 : Reg) (imm : Int64), op = .ADDI rd r1 (.int64 imm) ∧
              v = st.mach.data.regs.get r1 + imm.toBitVec.setWidth 32) ∨
           (∃ (r1 : Reg) (imm : Int64), op = .ANDI rd r1 (.int64 imm) ∧
              v = (st.mach.data.regs.get r1 &&& imm.toBitVec.setWidth 32)) ∨
           (∃ (r1 : Reg) (imm : Int64), op = .XORI rd r1 (.int64 imm) ∧
              v = (st.mach.data.regs.get r1 ^^^ imm.toBitVec.setWidth 32)) ∨
           (∃ (r1 : Reg) (imm : Int64), op = .SLTIU rd r1 (.int64 imm) ∧
              v =
                (if (st.mach.data.regs.get r1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32))
                ∨
           (∃ (r1 r2 : Reg), op = .ADD rd r1 r2 ∧
              v = st.mach.data.regs.get r1 + st.mach.data.regs.get r2) ∨
           (∃ (r1 r2 : Reg), op = .SUB rd r1 r2 ∧
              v = st.mach.data.regs.get r1 - st.mach.data.regs.get r2) ∨
           (∃ (r1 r2 : Reg), op = .OR rd r1 r2 ∧
              v = (st.mach.data.regs.get r1 ||| st.mach.data.regs.get r2)) ∨
           (∃ (r1 r2 : Reg), op = .SLTU rd r1 r2 ∧
              v =
                (if (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) then 1#32 else 0#32)))
                :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd v := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
          csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
          regs := st.mach.data.regs.set rd v },
        pc64 (pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun _ => by
    rcases hOp with ⟨r1, imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ | ⟨r1, imm, rfl, rfl⟩ |
      ⟨r1, imm, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩ |
      ⟨r1, r2, rfl, rfl⟩ | ⟨r1, r2, rfl, rfl⟩
    all_goals
      unfold execDecoded Instr.interp Operation.interp
      try unfold ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
      rw [pc64_add_nat]), rfl, rfl, rfl, rfl⟩

public theorem vc_step_br (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {op : Operation} {imm : Int64} {cond : Bool}
    (hPc : st.mach.pc = pc64 pc) (hd : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hAl : (if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz).toNat % 2 = 0)
    (hOp : (∃ r1 r2, op = .BEQ r1 r2 (.int64 imm) ∧
              (st.mach.data.regs.get r1 == st.mach.data.regs.get r2) = cond) ∨
           (∃ r1 r2, op = .BNE r1 r2 (.int64 imm) ∧
              (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) = cond) ∨
           (∃ r1 r2, op = .BLTU r1 r2 (.int64 imm) ∧
              (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) = cond)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mach.data.regs = st.mach.data.regs := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun _ => by
    rcases hOp with ⟨r1, r2, rfl, hC⟩ | ⟨r1, r2, rfl, hC⟩ | ⟨r1, r2, rfl, hC⟩
    all_goals
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
        Xlen.bits, bao1xCfg]
      cases cond
      · simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat] at hC ⊢
        rw [hC]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte] at hAl ⊢
        rw [hC, pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl),
    rfl, rfl, rfl, rfl⟩

public theorem vc_ra_even {ra : BitVec 32} (h : ra.toNat % 2 = 0) : (ra &&& ~~~1#32) = ra := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
  have hMask : (~~~(1#32 : BitVec 32)).toNat = 0xFFFF_FFFE := by decide
  rw [hMask]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi : i = 0
  · subst hi; simp [Nat.testBit_zero, h]
  · by_cases hi32 : i < 32
    · have ht : ∀ j : Fin 32, j.val ≠ 0 → (0xFFFF_FFFE : Nat).testBit j.val = true := by decide
      rw [ht ⟨i, hi32⟩ hi, Bool.and_true]
    · have hl : ra.toNat.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ra.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi32)))
      rw [hl, Bool.false_and]

public theorem vc_tree4_get_leaf {α : Type} (v : α) : ∀ (d idx : Nat),
    (Tree4.leaf v).get d idx = v
  | 0, _ => rfl
  | _ + 1, _ => rfl

public theorem vc_avRegs_get_set_same (fr : AvRegs) {r : Reg} (hr : r ≠ .x0) (v : AvVal) :
    (fr.set r v).get r = v := by
  unfold AvRegs.get AvRegs.set; dsimp only
  have h0b : (r.toFin.val == 0) = false :=
    beq_false_of_ne (fun h => hr (by cases r <;> first | rfl | cases h))
  simp only [h0b, Bool.false_eq_true, ↓reduceIte]
  exact Tree4.get_set_same (d := 3) (t := fr) (i := r.toFin.val) (v := v)

public theorem vc_avRegs_get_set_ne (fr : AvRegs) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : AvVal) :
    (fr.set r1 v).get r2 = fr.get r2 := by
  unfold AvRegs.get AvRegs.set; dsimp only
  by_cases h2 : r2 = .x0
  · subst h2; rfl
  · have h2b : (r2.toFin.val == 0) = false :=
      beq_false_of_ne (fun h => h2 (by cases r2 <;> first | rfl | cases h))
    simp only [h2b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : r1 = .x0
    · subst h1; rfl
    · have h1b : (r1.toFin.val == 0) = false :=
        beq_false_of_ne (fun h => h1 (by cases r1 <;> first | rfl | cases h))
      simp only [h1b, Bool.false_eq_true, ↓reduceIte]
      exact Tree4.get_set_ne 3 fr r1.toFin.val r2.toFin.val v
        (Nat.lt_trans r1.toFin.isLt (by decide)) (Nat.lt_trans r2.toFin.isLt (by decide))
        (fun h => hne (by cases r1 <;> cases r2 <;> first | rfl | cases h))

public theorem vc_b_tr {env : MmioEnv 32} {n1 n2 : Nat} {s0 s1 s2 : MmioState 32}
    (h1 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n1 s0 s1)
    (h2 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n2 s1 s2) :
    Boot0StepsAvoids env (fun p => isCryptoPcB p = true) (n1 + n2) s0 s2 :=
  boot0StepsAvoids_trans h1 h2

/-! ## 3. Exact `memset(dst, 0, 256)` & `memcpy(dst, src, len)` (`168, 256`) Proofs -/

private def ms256Cfg : AvCfg :=
  { stkBytes := 0, argSize := fun t => if t == 0 then 256 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 }

private def ms256Init : AvState :=
  ⟨0x6001_3dfc#32, false, avRegsInit 0 (.argPtr 0 0) (.lit 0#32) (.lit 256#32), .leaf .unk⟩

private def ms256CheckMid (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_3e3e#32) && (s.regs.get .sp == .spOff 0) &&
  (s.regs.get .ra == .symRa) && (s.regs.get .a3 == .argPtr 0 256) &&
  (s.regs.get .a4 == .argPtr 0 0) && (s.regs.get .a5 == .lit 0#32) &&
  (s.regs.get .a2 == .lit 256#32) &&
  (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s1 == .symCal .s1) &&
  (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
  (s.regs.get .s4 == .symCal .s4) && (s.regs.get .s5 == .symCal .s5) &&
  (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s7 == .symCal .s7) &&
  (s.regs.get .s8 == .symCal .s8) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11)

public theorem vc_memset_zero_256 (env : MmioEnv 32) {x : BitVec 32}
    (st : MmioState 32) (sp0 dst ra : BitVec 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_3dfc#32)
    (hSp : st.mach.data.regs.get .sp = sp0) (hSpAl : sp0.toNat % 4 = 0)
    (hSpSram : InSramSpan sp0 0)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = 256#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hDstAl : dst.toNat % 4 = 0) (hDstSram : InSramSpan dst 256) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = sp0 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ j < 256, st'.mach.data.dmem.get? (dst + BitVec.ofNat 32 j) = some 0) ∧
      (∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + 256 ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let e : AvEnv :=
    { spBase := sp0, stkBytes := 0, ra := ra, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then dst else 0#32
    , argSize := ms256Cfg.argSize, argWritable := ms256Cfg.argWritable
    , argAlign4 := ms256Cfg.argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨hSpAl, (by change 0 % 4 = 0; decide), (by change 0 ≤ 16384; decide),
      hSpSram, hRaAl, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ => exact ⟨fun _ => hDstAl, Or.inl hDstSram⟩
    | 1, _ | 2, _ | 3, _ => simp [e, ms256Cfg] at hPos
  have hM0 : AvStateMatches e ms256Init st := by
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa
    | x2 => exact ⟨Nat.le_refl _, by rw [hSp, BitVec.add_zero]⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | x10 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [e]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hA0, BitVec.add_zero]
    | x11 => exact hA1 | x12 => exact hA2 | _ => trivial
  have hProDec : (avRun ms256Cfg [] isCryptoPcB 14 ms256Init).map ms256CheckMid = some true := by
    decide
  cases hPro : avRun ms256Cfg [] isCryptoPcB 14 ms256Init with
  | none => rw [hPro] at hProDec; cases hProDec
  | some sM =>
    rw [hPro] at hProDec; simp only [Option.map_some, Option.some.injEq] at hProDec
    obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1⟩ :=
      avRun_sound env hE (fun _ h => by cases h) 14 hInv hM0 hPro
    have hD1 : ∀ a : BitVec 32, st1.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a =>
      hPres1 a (Nat.lt_or_ge a.toNat sp0.toNat) (fun t _ hw => by cases hw)
    unfold ms256CheckMid at hProDec
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hProDec
    rcases hProDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMD, hMPc⟩, hMSp⟩, hMRa⟩, hMA3⟩, hMA4⟩, hMA5⟩, hMA2⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    -- 64-word zero loop (`0x6001_3e3e → 0x6001_3e46`)
    have hd0 : boot0FetchDecode 0x6001_3e3e#32 = some (2, ⟨.SW .a5 ⟨.a4, .int64 0⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hd1 : boot0FetchDecode 0x6001_3e40#32 = some (2, ⟨.ADDI .a4 .a4 (.int64 4)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hd2 : boot0FetchDecode 0x6001_3e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hDstNw : dst.toNat + 256 < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 vc_sram_top_lt
    have hLoop : ∀ (k : Nat) (s : MmioState 32), 0 < k → k ≤ 64 →
        FiveCoreRealMemInv x s.mach.data.dmem →
        s.mach.pc = pc64 0x6001_3e3e#32 →
        s.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * (64 - k)) →
        s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 256 →
        s.mach.data.regs.get .a5 = 0#32 →
        ∃ s', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) (3 * k) s s' ∧
          s'.mmioLog = s.mmioLog ∧ FiveCoreRealMemInv x s'.mach.data.dmem ∧
          NonSramEq s.mach.data.dmem s'.mach.data.dmem ∧
          s'.mach.pc = pc64 0x6001_3e46#32 ∧
          s'.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 256 ∧
          (∀ r, r ≠ .a4 → s'.mach.data.regs.get r = s.mach.data.regs.get r) ∧
          (∀ j,
            4 * (64 - k) ≤ j → j < 256 →
            s'.mach.data.dmem.get? (dst + BitVec.ofNat 32 j) = some 0) ∧
          (∀ a : BitVec 32, (a.toNat < dst.toNat + 4 * (64 - k) ∨ dst.toNat + 256 ≤ a.toNat) →
            s'.mach.data.dmem.get? a = s.mach.data.dmem.get? a) := by
      intro k; induction k with
      | zero => intro _ hP; exact absurd hP (Nat.lt_irrefl 0)
      | succ m ih =>
        intro s _ hLe hInvS hPcS hA4S hA3S hA5S
        have hOffLe : 4 * (64 - (m + 1)) + 4 ≤ 256 := vc_sub_le4 hLe
        have hCurTo : (dst + BitVec.ofNat 32 (4 * (64 - (m + 1)))).toNat =
            dst.toNat + 4 * (64 - (m + 1)) :=
          vc_bv32_add_ofNat (Nat.lt_of_le_of_lt
            (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 4) hOffLe) _) hDstNw)
        have hSpan1 : InSramSpan (dst + BitVec.ofNat 32 (4 * (64 - (m + 1)))) 4 :=
          vc_sram_sub hDstSram hCurTo hOffLe
        obtain ⟨rawD, hRawD⟩ := vc_loadInt_sram hInvS.2.1 hSpan1
        obtain ⟨s1, st1, l1, pc1, r1, d1⟩ := vc_step_sw env hPcS hd0
          (by rw [hA4S, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
              exact vc_isAligned32 (by rw [hCurTo, Nat.add_mod, hDstAl, Nat.mul_mod_right]))
          (by
            rw [hA4S, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]; exact hRawD)
        have hD1' : s1.mach.data.dmem =
            Mem.storeInt s.mach.data.dmem (dst + BitVec.ofNat 32 (4 * (64 - (m + 1)))) 4 0 := by
          rw [d1, hA4S, hA5S, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]; rfl
        obtain ⟨hInv1', hNs1'⟩ := vc_storeInt_inv hInvS hSpan1 (v := 0)
        rw [← hD1'] at hInv1' hNs1'
        obtain ⟨s2, st2, l2, pc2, d2, r2⟩ := vc_step_alu env pc1 hd1 (Or.inl ⟨.a4, 4, rfl, rfl⟩)
        have hA4_2 : s2.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * (64 - m)) := by
          rw [r2, regFile_get_set_same _ (by decide), r1, hA4S, BitVec.add_assoc,
              show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl,
                ← BitVec.ofNat_add, vc_sub_step4 hLe]
        have hA3_2 : s2.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 256 := by
          rw [r2, regFile_get_set_of_ne _ (by decide), r1, hA3S]
        have hUlt2 : (s2.mach.data.regs.get .a4).ult (s2.mach.data.regs.get .a3) = decide (0 < m) :=
          by
          rw [hA4_2, hA3_2, BitVec.ult,
            vc_bv32_add_ofNat (Nat.lt_of_le_of_lt
              (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)) _) hDstNw),
            vc_bv32_add_ofNat hDstNw]
          simp only [decide_eq_decide]; exact vc_mul4_sub_lt hLe
        obtain ⟨s3, st3, l3, pc3, d3, r3⟩ := vc_step_br env pc2 hd2 (cond := decide (0 < m))
          (by cases m with
              | zero => decide
              | succ _ => simp only [decide_eq_true (Nat.succ_pos _), ↓reduceIte]; decide)
          (Or.inr (Or.inr ⟨.a4, .a3, rfl, hUlt2⟩))
        have hB3 := vc_b_tr (vc_boot0_step_avoids hPcS (by decide) st1)
          (vc_b_tr (vc_boot0_step_avoids pc1 (by decide) st2)
            (vc_boot0_step_avoids pc2 (by decide) st3))
        have hReg3 : ∀ r, r ≠ .a4 → s3.mach.data.regs.get r = s.mach.data.regs.get r :=
          fun r hr => by
          rw [r3, r2, regFile_get_set_of_ne _ hr.symm, r1]
        have hZ3 : ∀ j, 4 * (64 - (m + 1)) ≤ j → j < 4 * (64 - m) →
            s3.mach.data.dmem.get? (dst + BitVec.ofNat 32 j) = some 0 := fun j hj1 hj2 => by
          rw [d3, d2, hD1']
          have hEqA : dst + BitVec.ofNat 32 j =
              (dst + BitVec.ofNat 32 (4 * (64 - (m + 1)))) +
                BitVec.ofNat 32 (j - 4 * (64 - (m + 1))) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hj1]
          rw [hEqA]
          exact vc_storeInt_zero_byte (Nat.lt_of_le_of_lt hSpan1.2 vc_sram_top_lt)
            (Nat.sub_lt_left_of_lt_add hj1 (by rw [vc_sub_step4 hLe]; exact hj2))
        have hOut3 : ∀ a : BitVec 32,
            (a.toNat < dst.toNat + 4 * (64 - (m + 1)) ∨ dst.toNat + 4 * (64 - m) ≤ a.toNat) →
            s3.mach.data.dmem.get? a = s.mach.data.dmem.get? a := fun a hO => by
          rw [d3, d2, hD1']
          exact vc_storeInt_get?_out (Nat.lt_of_le_of_lt hSpan1.2 vc_sram_top_lt)
            (hCurTo ▸ by rwa [Nat.add_assoc, vc_sub_step4 hLe])
        cases m with
        | zero =>
          refine ⟨s3, hB3, by rw [l3, l2, l1], by rw [d3, d2]; exact hInv1',
            by rw [d3, d2]; exact hNs1', pc3, by rw [r3]; exact hA4_2, hReg3, hZ3, hOut3⟩
        | succ m' =>
          have hPc3' : s3.mach.pc = pc64 0x6001_3e3e#32 := by
            simpa [decide_eq_true (Nat.succ_pos m')] using pc3
          obtain ⟨sE, hBR, lR, hInvE, hNsE, pcE, hA4E, hRegE, hZE, hOutE⟩ :=
            ih s3 (Nat.succ_pos m') (Nat.le_of_succ_le hLe) (by rw [d3, d2]; exact hInv1') hPc3'
              (by rw [r3]; exact hA4_2) (by rw [r3]; exact hA3_2)
              (by rw [hReg3 .a5 (by decide), hA5S])
          have hBAll := vc_b_tr hB3 hBR
          rw [Nat.add_comm 3, ← Nat.mul_succ] at hBAll
          have hStepLe : 4 * (64 - (m' + 2)) ≤ 4 * (64 - (m' + 1)) :=
            Nat.mul_le_mul_left 4 (Nat.sub_le_sub_left (Nat.le_succ _) 64)
          have hEndLe : 4 * (64 - (m' + 1)) ≤ 256 :=
            Nat.mul_le_mul_left 4 (Nat.sub_le 64 _)
          refine ⟨sE, hBAll, lR.trans (by rw [l3, l2, l1]), hInvE,
            nonSramEq_trans (by rw [d3, d2]; exact hNs1') hNsE, pcE, hA4E,
            fun r hr => (hRegE r hr).trans (hReg3 r hr), fun j hj1 hj2 => ?_,
            fun a hO =>
              (hOutE a (vc_out_sub hO (Nat.add_le_add_left hStepLe _) (Nat.le_refl _))).trans
              (hOut3 a (vc_out_sub hO (Nat.le_refl _) (Nat.add_le_add_left hEndLe _)))⟩
          by_cases hj : j < 4 * (64 - (m' + 1))
          · have hAOut : (dst + BitVec.ofNat 32 j).toNat < dst.toNat + 4 * (64 - (m' + 1)) := by
              rw [vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj2 _) hDstNw)]
              exact Nat.add_lt_add_left hj _
            exact (hOutE _ (Or.inl hAOut)).trans (hZ3 j hj1 hj)
          · exact hZE j (Nat.le_of_not_lt hj) hj2
    obtain ⟨st2, hBL, hLL, hInv2, hNs2, hPc2, hA4_2, hReg2, hZ2, hOut2⟩ :=
      hLoop 64 st1 (by decide) (Nat.le_refl _) hInv1
        (by have h := hM1.1; rw [hMD, hMPc] at h; exact h)
        (by have h := hM1.2.1 .a4; rw [hMA4] at h; simpa [e] using h.2.2)
        (by have h := hM1.2.1 .a3; rw [hMA3] at h; simpa [e] using h.2.2)
        (by have h := hM1.2.1 .a5; rw [hMA5] at h; exact h)
    -- Epilogue (`0x6001_3e46 → ret`, 4 steps, zero stores)
    let sEpi0 : AvState := ⟨0x6001_3e46#32, false, sM.regs.set .a4 (.argPtr 0 256), sM.stk⟩
    have hEpiM : AvStateMatches e sEpi0 st2 := by
      refine ⟨hPc2, fun r => ?_, fun idx hIdx =>
        absurd hIdx (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by change 0 < 4; decide)
          (Nat.le_add_left 4 _)))⟩
      by_cases ha4 : r = .a4
      · subst ha4; dsimp only [sEpi0]
        rw [vc_avRegs_get_set_same _ (by decide)]
        refine ⟨by decide, Nat.le_refl _, ?_⟩
        dsimp only [e]; simp only [beq_self_eq_true, ↓reduceIte]; exact hA4_2
      · dsimp only [sEpi0]
        rw [vc_avRegs_get_set_ne _ (Ne.symm ha4), hReg2 r ha4]; exact hM1.2.1 r
    have hEpiDec : (avRun ms256Cfg [] isCryptoPcB 4 sEpi0).map (avCheckReturn 0) = some true := by
      have hEq : (avRun ms256Cfg [] isCryptoPcB 14 ms256Init).bind (fun sm =>
        (avRun ms256Cfg [] isCryptoPcB 4
          ⟨0x6001_3e46#32, false, sm.regs.set .a4 (.argPtr 0 256), sm.stk⟩).map
          (avCheckReturn 0)) = some true := by decide
      rw [hPro] at hEq; exact hEq
    cases hEpi : avRun ms256Cfg [] isCryptoPcB 4 sEpi0 with
    | none => rw [hEpi] at hEpiDec; cases hEpiDec
    | some sF =>
      rw [hEpi] at hEpiDec; simp only [Option.map_some, Option.some.injEq] at hEpiDec
      obtain ⟨n3, st3, hB3, hL3, hInv3, hNs3, hPres3, hM3⟩ :=
        avRun_sound env hE (fun _ h => by cases h) 4 hInv2 hEpiM hEpi
      have hD3 : ∀ a : BitVec 32, st3.mach.data.dmem.get? a = st2.mach.data.dmem.get? a := fun a =>
        hPres3 a (Nat.lt_or_ge a.toNat sp0.toNat) (fun t _ hw => by cases hw)
      unfold avCheckReturn at hEpiDec; simp only [Bool.and_eq_true, beq_iff_eq] at hEpiDec
      rcases hEpiDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFD, hFSp⟩, hFS0⟩, hFS1⟩, hFS2⟩, hFS3⟩, hFS4⟩, hFS5⟩,
        hFS6⟩, hFS7⟩, hFS8⟩, hFS9⟩, hFS10⟩, hFS11⟩
      refine ⟨_, st3, vc_b_tr (vc_b_tr hB1 hBL) hB3, hL3.trans (hLL.trans hL1), hInv3,
        nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
        by have h := hM3.1; rw [hFD] at h; exact h,
        by have h := hM3.2.1 .sp; rw [hFSp] at h; simpa using h.2, ?_,
        fun j hj => (hD3 _).trans (hZ2 j (Nat.zero_le _) hj),
        fun a hO => (hD3 a).trans ((hOut2 a (by simpa using hO)).trans (hD1 a))⟩
      intro r hr
      simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (have h := hM3.2.1 .s0; rw [hFS0] at h; exact h)
        | (have h := hM3.2.1 .s1; rw [hFS1] at h; exact h)
        | (have h := hM3.2.1 .s2; rw [hFS2] at h; exact h)
        | (have h := hM3.2.1 .s3; rw [hFS3] at h; exact h)
        | (have h := hM3.2.1 .s4; rw [hFS4] at h; exact h)
        | (have h := hM3.2.1 .s5; rw [hFS5] at h; exact h)
        | (have h := hM3.2.1 .s6; rw [hFS6] at h; exact h)
        | (have h := hM3.2.1 .s7; rw [hFS7] at h; exact h)
        | (have h := hM3.2.1 .s8; rw [hFS8] at h; exact h)
        | (have h := hM3.2.1 .s9; rw [hFS9] at h; exact h)
        | (have h := hM3.2.1 .s10; rw [hFS10] at h; exact h)
        | (have h := hM3.2.1 .s11; rw [hFS11] at h; exact h)

private def mcCfg (len : Nat) : AvCfg :=
  { stkBytes := 16, argSize := fun t => if t == 0 then len else if t == 1 then len else 0
  , argWritable := fun t => t == 0, argAlign4 := fun t => t == 0 || t == 1 }

private def mcInit (len : Nat) : AvState :=
  ⟨0x6001_3df4#32, false,
   avRegsInit 16 (.argPtr 0 0) (.argPtr 1 0) (.lit (BitVec.ofNat 32 len)), .leaf .unk⟩

private def mcCheckMid (len : Nat) (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_3eb4#32) &&
  (s.regs.get .t6 == .argPtr 0 0) && (s.regs.get .a2 == .argPtr 1 0) &&
  (s.regs.get .a3 == .argPtr 0 len)

public theorem vc_memcpy_aligned_exact (env : MmioEnv 32) {x : BitVec 32} (len : Nat)
    (hLen : len = 168 ∨ len = 256)
    (st : MmioState 32) (spBase dst src ra : BitVec 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_3df4#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 16)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 len)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hDstAl : dst.toNat % 4 = 0) (hDstSram : InSramSpan dst len)
    (hDisjSp : SpansDisj dst len spBase 16) (hDisjSrc : SpansDisj dst len src len)
    (hSrcSp : SpansDisj src len spBase 16)
    (hSrcAl : src.toNat % 4 = 0) (hSrcOk : InSramSpan src len ∨ InBoot0RomSpan src len) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ j < len, st'.mach.data.dmem.get? (dst + BitVec.ofNat 32 j) =
        st.mach.data.dmem.get? (src + BitVec.ofNat 32 j)) ∧
      (∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 16 ≤ a.toNat) →
        (a.toNat < dst.toNat ∨ dst.toNat + len ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let e : AvEnv :=
    { spBase := spBase, stkBytes := 16, ra := ra, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then dst else if t == 1 then src else 0#32
    , argSize := (mcCfg len).argSize, argWritable := (mcCfg len).argWritable
    , argAlign4 := (mcCfg len).argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨hSpAl, (by change 16 % 4 = 0; decide), (by change 16 ≤ 16384; decide),
      hSpSram, hRaAl, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ => exact ⟨fun _ => hDstAl, hDstSram, hDisjSp⟩
    | 1, _ => exact ⟨fun _ => hSrcAl, hSrcOk⟩
    | 2, _ | 3, _ => simp [e, mcCfg] at hPos
  have hM0 : AvStateMatches e (mcInit len) st := by
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 => exact ⟨Nat.le_refl _, hSp⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | x10 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [e]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hA0, BitVec.add_zero]
    | x11 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [e]
      simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      rw [hA1, BitVec.add_zero]
    | x12 => exact hA2 | _ => trivial
  have hProDec : (avRun (mcCfg len) [] isCryptoPcB 18 (mcInit len)).map (mcCheckMid len) =
      some true := by rcases hLen with rfl | rfl <;> decide
  cases hPro : avRun (mcCfg len) [] isCryptoPcB 18 (mcInit len) with
  | none => rw [hPro] at hProDec; cases hProDec
  | some sM =>
    rw [hPro] at hProDec; simp only [Option.map_some, Option.some.injEq] at hProDec
    obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1⟩ :=
      avRun_sound env hE (fun _ h => by cases h) 18 hInv hM0 hPro
    unfold mcCheckMid at hProDec
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hProDec
    rcases hProDec with ⟨⟨⟨⟨hMD, hMPc⟩, hMT6⟩, hMA2⟩, hMA3⟩
    have hDstNw : dst.toNat + len < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 vc_sram_top_lt
    have hSrcNw : src.toNat + len < 2 ^ 32 := by
      rcases hSrcOk with hS | hR
      · exact Nat.lt_of_le_of_lt hS.2 vc_sram_top_lt
      · exact Nat.lt_of_le_of_lt hR.2 vc_rom_top_lt
    have hSrcPres1 : ∀ j < len,
        st1.mach.data.dmem.get? (src + BitVec.ofNat 32 j) =
          st.mach.data.dmem.get? (src + BitVec.ofNat 32 j) := fun j hj => by
      have hSTo : (src + BitVec.ofNat 32 j).toNat = src.toNat + j :=
        vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hSrcNw)
      apply hPres1
      · dsimp only [e]; rw [hSTo]; exact vc_disj_pt hSrcSp hj
      · intro tag hTag hWr _
        match tag, hTag with
        | 0, _ =>
          dsimp only [e, mcCfg]; simp only [beq_self_eq_true, ↓reduceIte]
          rw [hSTo]; exact vc_disj_pt hDisjSrc.symm hj
        | 1, _ | 2, _ | 3, _ => simp [e, mcCfg] at hWr
    -- Word copy loop (`nW = len / 4`)
    have hd0 : boot0FetchDecode 0x6001_3eb4#32 = some (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hd1 : boot0FetchDecode 0x6001_3eb6#32 = some (4, ⟨.SW .a5 ⟨.t6, .int64 0⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hd2 : boot0FetchDecode 0x6001_3eba#32 = some (2, ⟨.ADDI .t6 .t6 (.int64 4)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hd3 : boot0FetchDecode 0x6001_3ebc#32 = some (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hd4 : boot0FetchDecode 0x6001_3ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    let nW := len / 4
    have hNW : 4 * nW = len := by rcases hLen with rfl | rfl <;> decide
    have hLoop : ∀ (k : Nat) (s : MmioState 32), 0 < k → k ≤ nW →
        FiveCoreRealMemInv x s.mach.data.dmem → s.mach.pc = pc64 0x6001_3eb4#32 →
        s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (nW - k)) →
        s.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (nW - k)) →
        s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 len →
        ∃ s', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) (5 * k) s s' ∧
          s'.mmioLog = s.mmioLog ∧ FiveCoreRealMemInv x s'.mach.data.dmem ∧
          NonSramEq s.mach.data.dmem s'.mach.data.dmem ∧
          s'.mach.pc = pc64 0x6001_3ec2#32 ∧
          s'.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 len ∧
          s'.mach.data.regs.get .a2 = src + BitVec.ofNat 32 len ∧
          (∀ r, r ≠ .a5 → r ≠ .t6 → r ≠ .a2 → s'.mach.data.regs.get r = s.mach.data.regs.get r) ∧
          (∀ j, 4 * (nW - k) ≤ j → j < len →
            s'.mach.data.dmem.get? (dst + BitVec.ofNat 32 j) =
              s.mach.data.dmem.get? (src + BitVec.ofNat 32 j)) ∧
          (∀ a : BitVec 32, (a.toNat < dst.toNat + 4 * (nW - k) ∨ dst.toNat + len ≤ a.toNat) →
            s'.mach.data.dmem.get? a = s.mach.data.dmem.get? a) := by
      intro k; induction k with
      | zero => intro _ hP; exact absurd hP (Nat.lt_irrefl 0)
      | succ m ih =>
        intro s _ hLe hInvS hPcS hT6S hA2S hA3S
        have hOffLe : 4 * (nW - (m + 1)) + 4 ≤ len := hNW ▸ vc_sub_le4 hLe
        have hOffLe0 : 4 * (nW - (m + 1)) ≤ len := Nat.le_trans (Nat.le_add_right _ 4) hOffLe
        have hSrcTo : (src + BitVec.ofNat 32 (4 * (nW - (m + 1)))).toNat =
            src.toNat + 4 * (nW - (m + 1)) :=
          vc_bv32_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe0 _) hSrcNw)
        have hDstTo : (dst + BitVec.ofNat 32 (4 * (nW - (m + 1)))).toNat =
            dst.toNat + 4 * (nW - (m + 1)) :=
          vc_bv32_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe0 _) hDstNw)
        have hRawSrc : ∃ raw, Mem.loadInt s.mach.data.dmem
            (src + BitVec.ofNat 32 (4 * (nW - (m + 1)))) 4 = some raw := by
          rcases hSrcOk with hS | hR
          · exact vc_loadInt_sram hInvS.2.1 (vc_sram_sub hS hSrcTo hOffLe)
          · exact vc_loadInt_rom hInvS (vc_rom_sub hR hSrcTo hOffLe)
        obtain ⟨rawS, hRawS⟩ := hRawSrc
        obtain ⟨s1, st1, l1, pc1, d1, r1⟩ := vc_step_lw env hPcS hd0
          (by rw [hA2S, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
              exact vc_isAligned32 (by rw [hSrcTo, Nat.add_mod, hSrcAl, Nat.mul_mod_right]))
          (by
            rw [hA2S, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]; exact hRawS)
        have hT6_1 : s1.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (nW - (m + 1))) := by
          rw [r1, regFile_get_set_of_ne _ (by decide), hT6S]
        have hSpan1 : InSramSpan (dst + BitVec.ofNat 32 (4 * (nW - (m + 1)))) 4 :=
          vc_sram_sub hDstSram hDstTo hOffLe
        obtain ⟨rawD, hRawD⟩ := vc_loadInt_sram (d1.symm ▸ hInvS.2.1) hSpan1
        obtain ⟨s2, st2, l2, pc2, r2, d2⟩ := vc_step_sw env pc1 hd1
          (by rw [hT6_1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
              exact vc_isAligned32 (by rw [hDstTo, Nat.add_mod, hDstAl, Nat.mul_mod_right]))
          (by
            rw [hT6_1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]; exact hRawD)
        have hD2' : s2.mach.data.dmem =
            Mem.storeInt s.mach.data.dmem (dst + BitVec.ofNat 32 (4 * (nW - (m + 1)))) 4
              (BitVec.ofInt 32 rawS).toInt := by
          rw [d2, d1, hT6_1, r1, regFile_get_set_same _ (by decide),
              show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        obtain ⟨hInv2', hNs2'⟩ := vc_storeInt_inv hInvS hSpan1 (v := (BitVec.ofInt 32 rawS).toInt)
        rw [← hD2'] at hInv2' hNs2'
        obtain ⟨s3, st3, l3, pc3, d3, r3⟩ := vc_step_alu env pc2 hd2 (Or.inl ⟨.t6, 4, rfl, rfl⟩)
        obtain ⟨s4, st4, l4, pc4, d4, r4⟩ := vc_step_alu env pc3 hd3 (Or.inl ⟨.a2, 4, rfl, rfl⟩)
        have hT6_4 : s4.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (nW - m)) := by
          rw [r4, regFile_get_set_of_ne _ (by decide), r3, regFile_get_set_same _ (by decide),
              r2, hT6_1, BitVec.add_assoc,
              show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl,
                ← BitVec.ofNat_add, vc_sub_step4 hLe]
        have hA2_4 : s4.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (nW - m)) := by
          rw [r4, regFile_get_set_same _ (by decide), r3, regFile_get_set_of_ne _ (by decide),
              r2, r1, regFile_get_set_of_ne _ (by decide), hA2S, BitVec.add_assoc,
              show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl,
                ← BitVec.ofNat_add, vc_sub_step4 hLe]
        have hA3_4 : s4.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 len := by
          rw [r4, regFile_get_set_of_ne _ (by decide), r3, regFile_get_set_of_ne _ (by decide),
              r2, r1, regFile_get_set_of_ne _ (by decide), hA3S]
        have hUlt4 : (s4.mach.data.regs.get .t6).ult (s4.mach.data.regs.get .a3) = decide (0 < m) :=
          by
          rw [hT6_4, hA3_4, BitVec.ult,
            vc_bv32_add_ofNat (Nat.lt_of_le_of_lt
              (Nat.add_le_add_left (hNW ▸ Nat.mul_le_mul_left 4 (Nat.sub_le _ _)) _) hDstNw),
            vc_bv32_add_ofNat hDstNw, ← hNW]
          simp only [decide_eq_decide]; exact vc_mul4_sub_lt hLe
        obtain ⟨s5, st5, l5, pc5, d5, r5⟩ := vc_step_br env pc4 hd4 (cond := decide (0 < m))
          (by cases m with
              | zero => decide
              | succ _ => simp only [decide_eq_true (Nat.succ_pos _), ↓reduceIte]; decide)
          (Or.inr (Or.inr ⟨.t6, .a3, rfl, hUlt4⟩))
        have hB5 := vc_b_tr (vc_boot0_step_avoids hPcS (by decide) st1)
          (vc_b_tr (vc_boot0_step_avoids pc1 (by decide) st2)
            (vc_b_tr (vc_boot0_step_avoids pc2 (by decide) st3)
              (vc_b_tr (vc_boot0_step_avoids pc3 (by decide) st4)
                (vc_boot0_step_avoids pc4 (by decide) st5))))
        have hReg5 : ∀ r, r ≠ .a5 → r ≠ .t6 → r ≠ .a2 →
            s5.mach.data.regs.get r = s.mach.data.regs.get r := fun r h1 h2 h3 => by
          rw [r5, r4, regFile_get_set_of_ne _ h3.symm, r3, regFile_get_set_of_ne _ h2.symm,
              r2, r1, regFile_get_set_of_ne _ h1.symm]
        have hSrcNw1 : (src + BitVec.ofNat 32 (4 * (nW - (m + 1)))).toNat + 4 < 2 ^ 32 := by
          rw [hSrcTo, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe _) hSrcNw
        have hDstNw1 : (dst + BitVec.ofNat 32 (4 * (nW - (m + 1)))).toNat + 4 < 2 ^ 32 :=
          Nat.lt_of_le_of_lt hSpan1.2 vc_sram_top_lt
        have hCp5 : ∀ j, 4 * (nW - (m + 1)) ≤ j → j < 4 * (nW - m) →
            s5.mach.data.dmem.get? (dst + BitVec.ofNat 32 j) =
              s.mach.data.dmem.get? (src + BitVec.ofNat 32 j) := fun j hj1 hj2 => by
          rw [d5, d4, d3, hD2']
          have hEqD : dst + BitVec.ofNat 32 j =
              (dst + BitVec.ofNat 32 (4 * (nW - (m + 1)))) +
                BitVec.ofNat 32 (j - 4 * (nW - (m + 1))) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hj1]
          have hEqS : src + BitVec.ofNat 32 j =
              (src + BitVec.ofNat 32 (4 * (nW - (m + 1)))) +
                BitVec.ofNat 32 (j - 4 * (nW - (m + 1))) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hj1]
          rw [hEqD, hEqS]
          exact vc_storeInt_copy_bytes hDstNw1 hSrcNw1 hRawS _
            (Nat.sub_lt_left_of_lt_add hj1 (by rw [vc_sub_step4 hLe]; exact hj2))
        have hOut5 : ∀ a : BitVec 32,
            (a.toNat < dst.toNat + 4 * (nW - (m + 1)) ∨ dst.toNat + 4 * (nW - m) ≤ a.toNat) →
            s5.mach.data.dmem.get? a = s.mach.data.dmem.get? a := fun a hO => by
          rw [d5, d4, d3, hD2']
          exact vc_storeInt_get?_out hDstNw1 (hDstTo ▸ by rwa [Nat.add_assoc, vc_sub_step4 hLe])
        cases m with
        | zero =>
          refine ⟨s5, hB5, by rw [l5, l4, l3, l2, l1], by rw [d5, d4, d3]; exact hInv2',
            by rw [d5, d4, d3]; exact hNs2', pc5,
            by rw [r5, hT6_4, Nat.sub_zero, hNW], by rw [r5, hA2_4, Nat.sub_zero, hNW],
            hReg5, fun j hj1 hj2 => hCp5 j hj1 (by rwa [Nat.sub_zero, hNW]),
            fun a hO => hOut5 a (by rwa [Nat.sub_zero, hNW])⟩
        | succ m' =>
          have hPc5' : s5.mach.pc = pc64 0x6001_3eb4#32 := by
            simpa [decide_eq_true (Nat.succ_pos m')] using pc5
          obtain ⟨sE, hBR, lR, hInvE, hNsE, pcE, hT6E, hA2E, hRegE, hCpE, hOutE⟩ :=
            ih s5 (Nat.succ_pos m') (Nat.le_of_succ_le hLe) (by rw [d5, d4, d3]; exact hInv2') hPc5'
              (by rw [r5]; exact hT6_4) (by rw [r5]; exact hA2_4) (by rw [r5]; exact hA3_4)
          have hBAll := vc_b_tr hB5 hBR
          rw [Nat.add_comm 5, ← Nat.mul_succ] at hBAll
          have hStepLe : 4 * (nW - (m' + 2)) ≤ 4 * (nW - (m' + 1)) :=
            Nat.mul_le_mul_left 4 (Nat.sub_le_sub_left (Nat.le_succ _) nW)
          have hEndLe : 4 * (nW - (m' + 1)) ≤ len :=
            hNW ▸ Nat.mul_le_mul_left 4 (Nat.sub_le nW _)
          refine ⟨sE, hBAll, lR.trans (by rw [l5, l4, l3, l2, l1]), hInvE,
            nonSramEq_trans (by rw [d5, d4, d3]; exact hNs2') hNsE, pcE, hT6E, hA2E,
            fun r h1 h2 h3 => (hRegE r h1 h2 h3).trans (hReg5 r h1 h2 h3),
            fun j hj1 hj2 => ?_,
            fun a hO =>
              (hOutE a (vc_out_sub hO (Nat.add_le_add_left hStepLe _) (Nat.le_refl _))).trans
              (hOut5 a (vc_out_sub hO (Nat.le_refl _) (Nat.add_le_add_left hEndLe _)))⟩
          by_cases hj : j < 4 * (nW - (m' + 1))
          · have hAOut : (dst + BitVec.ofNat 32 j).toNat < dst.toNat + 4 * (nW - (m' + 1)) := by
              rw [vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj2 _) hDstNw)]
              exact Nat.add_lt_add_left hj _
            exact (hOutE _ (Or.inl hAOut)).trans (hCp5 j hj1 hj)
          · have hSrcOut : (src + BitVec.ofNat 32 j).toNat < dst.toNat + 4 * (nW - (m' + 2)) ∨
                dst.toNat + 4 * (nW - (m' + 1)) ≤ (src + BitVec.ofNat 32 j).toNat := by
              rw [vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj2 _) hSrcNw)]
              exact vc_out_sub (vc_disj_pt hDisjSrc.symm hj2)
                (Nat.le_add_right _ _) (Nat.add_le_add_left hEndLe _)
            exact (hCpE j (Nat.le_of_not_lt hj) hj2).trans (hOut5 _ hSrcOut)
    obtain ⟨st2, hBL, hLL, hInv2, hNs2, hPc2, hT6_2, hA2_2, hReg2, hCp2, hOut2⟩ :=
      hLoop nW st1 (by rcases hLen with rfl | rfl <;> decide) (Nat.le_refl _) hInv1
        (by have h := hM1.1; rw [hMD, hMPc] at h; exact h)
        (by have h := hM1.2.1 .t6; rw [hMT6] at h; simpa [e] using h.2.2)
        (by have h := hM1.2.1 .a2; rw [hMA2] at h; simpa [e] using h.2.2)
        (by have h := hM1.2.1 .a3; rw [hMA3] at h; simpa [e] using h.2.2)
    -- Epilogue (`0x6001_3ec2 → ret`, 8 steps)
    let sEpi0 : AvState :=
      ⟨0x6001_3ec2#32, false,
       ((sM.regs.set .t6 (.argPtr 0 len)).set .a2 (.argPtr 1 len)).set .a5 .unk, sM.stk⟩
    have hEpiM : AvStateMatches e sEpi0 st2 := by
      refine ⟨hPc2, fun r => ?_, fun idx hIdx hNotUnk => ?_⟩
      · by_cases ha5 : r = .a5
        · subst ha5; dsimp only [sEpi0]; rw [vc_avRegs_get_set_same _ (by decide)]; trivial
        · by_cases ha2 : r = .a2
          · subst ha2; dsimp only [sEpi0]
            rw [vc_avRegs_get_set_ne _ (by decide), vc_avRegs_get_set_same _ (by decide)]
            refine ⟨by decide, Nat.le_refl _, ?_⟩
            dsimp only [e]
            simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte,
              Bool.false_eq_true]
            exact hA2_2
          · by_cases ht6 : r = .t6
            · subst ht6; dsimp only [sEpi0]
              rw [vc_avRegs_get_set_ne _ (by decide), vc_avRegs_get_set_ne _ (by decide),
                  vc_avRegs_get_set_same _ (by decide)]
              refine ⟨by decide, Nat.le_refl _, ?_⟩
              dsimp only [e]; simp only [beq_self_eq_true, ↓reduceIte]; exact hT6_2
            · dsimp only [sEpi0]
              rw [vc_avRegs_get_set_ne _ (Ne.symm ha5), vc_avRegs_get_set_ne _ (Ne.symm ha2),
                  vc_avRegs_get_set_ne _ (Ne.symm ht6), hReg2 r ha5 ht6 ha2]
              exact hM1.2.1 r
      · obtain ⟨w, hLd, hW⟩ := hM1.2.2 idx hIdx hNotUnk
        refine ⟨w, ?_, hW⟩
        have hAg : ∀ i < 4,
          st2.mach.data.dmem.get? ((spBase + BitVec.ofNat 32 (4 * idx)) + BitVec.ofNat 32 i) =
            st1.mach.data.dmem.get? ((spBase + BitVec.ofNat 32 (4 * idx)) + BitVec.ofNat 32 i) :=
              fun i hi => by
          apply hOut2
          have hSpNw : spBase.toNat + 16 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpSram.2 vc_sram_top_lt
          change 4 * idx + 4 ≤ 16 at hIdx
          have hTo0 : (spBase + BitVec.ofNat 32 (4 * idx)).toNat = spBase.toNat + 4 * idx :=
            vc_bv32_add_ofNat (Nat.lt_of_le_of_lt
              (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 4) hIdx) _) hSpNw)
          have hLt16 : 4 * idx + i < 16 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hIdx
          rw [vc_bv32_add_ofNat (hTo0 ▸ by
                rw [Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hLt16 _) hSpNw),
              hTo0, Nat.add_assoc, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
          exact vc_disj_pt hDisjSp.symm hLt16
        rw [← hLd, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
        rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
        apply List.map_congr_left; intro i hi; exact hAg i (List.mem_range.mp hi)
    let eRo : AvEnv := { e with argWritable := fun _ => false }
    have hERo : AvEnvValid eRo := by
      refine ⟨hSpAl, (by change 16 % 4 = 0; decide), (by change 16 ≤ 16384; decide),
        hSpSram, hRaAl, fun tag hTag hPos => ?_⟩
      rcases tag with _ | _ | _ | _ | tag
      · dsimp only [eRo, e, mcCfg]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        exact ⟨fun _ => hDstAl, Or.inl hDstSram⟩
      · dsimp only [eRo, e, mcCfg]
        simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        exact ⟨fun _ => hSrcAl, hSrcOk⟩
      · simp [eRo, e, mcCfg] at hPos
      · simp [eRo, e, mcCfg] at hPos
      · exact absurd hTag (Nat.not_lt.mpr (Nat.le_add_left 4 tag))
    have hEpiDec : (avRun (AvCfg.ofEnv eRo) [] isCryptoPcB 8 sEpi0).map (avCheckReturn 16) =
        some true := by
      have hEq : (avRun (mcCfg len) [] isCryptoPcB 18 (mcInit len)).bind (fun sm =>
        (avRun { mcCfg len with argWritable := fun _ => false } [] isCryptoPcB 8
          ⟨0x6001_3ec2#32, false,
           ((sm.regs.set .t6 (.argPtr 0 len)).set .a2 (.argPtr 1 len)).set .a5 .unk,
           sm.stk⟩).map (avCheckReturn 16)) = some true := by rcases hLen with rfl | rfl <;> decide
      rw [hPro] at hEq; exact hEq
    cases hEpiRo : avRun (AvCfg.ofEnv eRo) [] isCryptoPcB 8 sEpi0 with
    | none => rw [hEpiRo] at hEpiDec; cases hEpiDec
    | some sF =>
      rw [hEpiRo] at hEpiDec; simp only [Option.map_some, Option.some.injEq] at hEpiDec
      have hEpiMRo : AvStateMatches eRo sEpi0 st2 := hEpiM
      obtain ⟨n3, st3, hB3, hL3, hInv3, hNs3, hPres3, hM3⟩ :=
        avRun_sound env hERo (fun _ h => by cases h) 8 hInv2 hEpiMRo hEpiRo
      unfold avCheckReturn at hEpiDec; simp only [Bool.and_eq_true, beq_iff_eq] at hEpiDec
      rcases hEpiDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFD, hFSp⟩, hFS0⟩, hFS1⟩, hFS2⟩, hFS3⟩, hFS4⟩, hFS5⟩,
        hFS6⟩, hFS7⟩, hFS8⟩, hFS9⟩, hFS10⟩, hFS11⟩
      refine ⟨_, st3, vc_b_tr (vc_b_tr hB1 hBL) hB3, hL3.trans (hLL.trans hL1), hInv3,
        nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
        by have h := hM3.1; rw [hFD] at h; exact h,
        by have h := hM3.2.1 .sp; rw [hFSp] at h; exact h.2, ?_, ?_, ?_⟩
      · intro r hr
        simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (have h := hM3.2.1 .s0; rw [hFS0] at h; exact h)
          | (have h := hM3.2.1 .s1; rw [hFS1] at h; exact h)
          | (have h := hM3.2.1 .s2; rw [hFS2] at h; exact h)
          | (have h := hM3.2.1 .s3; rw [hFS3] at h; exact h)
          | (have h := hM3.2.1 .s4; rw [hFS4] at h; exact h)
          | (have h := hM3.2.1 .s5; rw [hFS5] at h; exact h)
          | (have h := hM3.2.1 .s6; rw [hFS6] at h; exact h)
          | (have h := hM3.2.1 .s7; rw [hFS7] at h; exact h)
          | (have h := hM3.2.1 .s8; rw [hFS8] at h; exact h)
          | (have h := hM3.2.1 .s9; rw [hFS9] at h; exact h)
          | (have h := hM3.2.1 .s10; rw [hFS10] at h; exact h)
          | (have h := hM3.2.1 .s11; rw [hFS11] at h; exact h)
      · intro j hj
        have hOutSp : (dst + BitVec.ofNat 32 j).toNat < spBase.toNat ∨
            spBase.toNat + 16 ≤ (dst + BitVec.ofNat 32 j).toNat := by
          rw [vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hDstNw)]
          exact vc_disj_pt hDisjSp hj
        exact (hPres3 _ hOutSp (fun _ _ hw => by cases hw)).trans
          ((hCp2 j (by rw [Nat.sub_self, Nat.mul_zero]; exact Nat.zero_le j) hj).trans
            (hSrcPres1 j hj))
      · intro a hOutSp hOutDst
        have hOutArg : ∀ tag < 4, e.argWritable tag = true → 0 < e.argSize tag →
            a.toNat < (e.argBase tag).toNat ∨ (e.argBase tag).toNat + e.argSize tag ≤ a.toNat := by
          intro tag hTag hWr _
          match tag, hTag with
          | 0, _ => exact hOutDst
          | 1, _ | 2, _ | 3, _ => simp [e, mcCfg] at hWr
        exact (hPres3 a hOutSp (fun _ _ hw => by cases hw)).trans
          ((hOut2 a (by simpa using hOutDst)).trans (hPres1 a hOutSp hOutArg))

/-! ## 4. Certified `AvSummarySound` Proofs (`proj_*`, `niels_*`, `tbl_build`, `scalar_*`,
`try_from`) -/

public theorem av_proj_as_ext_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avProjAsExtSummary :=
  av_prove_summary env (summs := avBaseSumms) avProjAsExtSummary 30 rfl rfl (by decide) (by decide)
    (avBaseSumms_sound env) (by decide)

public theorem av_comp_as_ext_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avCompAsExtSummary :=
  av_prove_summary env (summs := avBaseSumms) avCompAsExtSummary 41 rfl rfl (by decide) (by decide)
    (avBaseSumms_sound env) (by decide)

private def pdCk1_pc : BitVec 32 := 0x6000f51a#32
private def pdCk1_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x60010e52#32), (.sp, .spOff 416), (.a0, .spOff 496), (.a1, .spOff 696),
   (.s8, .symCal .s8), (.s9, .symCal .s9), (.s10, .symCal .s10), (.s11, .symCal .s11),
   (.t5, .lit 0x00000013#32)]
private def pdCk1_stk : List (Nat × AvVal) :=
  [(104, .symCal .s7), (105, .symCal .s6), (106, .symCal .s5), (107, .symCal .s4),
   (108, .argPtr 1 0), (109, .argPtr 0 0), (110, .argPtr 1 40), (111, .spOff 696),
   (179, .lit 0x00000000#32), (181, .lit 0x00000000#32), (183, .lit 0x00000000#32),
   (187, .lit 0x00000000#32), (189, .lit 0x00000000#32), (191, .lit 0x00000000#32),
   (193, .lit 0x00000000#32), (195, .symCal .s3), (196, .symCal .s2), (197, .symCal .s1),
   (198, .symCal .s0), (199, .symRa)]
private def pdCk1_st : AvState :=
  ⟨pdCk1_pc, false, avMkRegs pdCk1_regs, avMkStk pdCk1_stk⟩

private def pdCk2_pc : BitVec 32 := 0x60010ea6#32
private def pdCk2_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 448), (.s0, .spOff 640), (.s1, .argPtr 1 64), (.a0, .spOff 656),
   (.s2, .argPtr 0 0), (.s3, .argPtr 1 0), (.s4, .symCal .s4), (.s5, .symCal .s5),
   (.s6, .symCal .s6), (.s7, .symCal .s7), (.s8, .symCal .s8), (.s9, .symCal .s9),
   (.s10, .symCal .s10), (.s11, .symCal .s11)]
private def pdCk2_stk : List (Nat × AvVal) :=
  [(104, .symCal .s7), (105, .symCal .s6), (106, .symCal .s5), (107, .symCal .s4),
   (175, .lit 0x00000000#32), (179, .lit 0x00000000#32), (181, .lit 0x00000000#32),
   (183, .lit 0x00000000#32), (187, .lit 0x00000000#32), (189, .lit 0x00000000#32),
   (191, .lit 0x00000000#32), (193, .lit 0x00000000#32), (195, .symCal .s3), (196, .symCal .s2),
   (197, .symCal .s1), (198, .symCal .s0), (199, .symRa)]
private def pdCk2_st : AvState :=
  ⟨pdCk2_pc, false, avMkRegs pdCk2_regs, avMkStk pdCk2_stk⟩

private theorem pd_ck1 :
    (avRun (avCfgOfSummary avProjDoubleSummary) avBaseSumms isCryptoPcB 360
      (avInitOfSummary avProjDoubleSummary)).map
      (fun s => avStateCovers s pdCk1_pc false pdCk1_regs pdCk1_stk) = some true := by
  decide +kernel

private theorem pd_ck2 :
    (avRun (avCfgOfSummary avProjDoubleSummary) avBaseSumms isCryptoPcB 360 pdCk1_st).map
      (fun s => avStateCovers s pdCk2_pc false pdCk2_regs pdCk2_stk) = some true := by
  decide +kernel

private theorem pd_ck3 :
    (avRun (avCfgOfSummary avProjDoubleSummary) avBaseSumms isCryptoPcB 341 pdCk2_st).map
      (avCheckReturn avProjDoubleSummary.stkNeed) = some true := by decide +kernel

public theorem av_proj_double_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avProjDoubleSummary :=
  av_prove_summary_cont env avProjDoubleSummary rfl rfl (by decide) (by decide)
    fun hE hCfg hInv hM0 => by
      have hS := avBaseSumms_sound env (x := x)
      obtain ⟨_, _, hB1, hL1, hI1, hN1, hP1, hM1⟩ :=
        avRun_checkpoint_step env hE hS hInv hM0 (hCfg.symm ▸ pd_ck1)
      obtain ⟨_, _, hB2, hL2, hI2, hN2, hP2, hM2⟩ :=
        avRun_checkpoint_trans env hE hS hB1 hL1 hI1 hN1 hP1 hM1 (hCfg.symm ▸ pd_ck2)
      exact avRun_finish_trans env hE hS hB2 hL2 hI2 hN2 hP2 hM2 (hCfg.symm ▸ pd_ck3)

public theorem av_niels_add_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avNielsAddSummary :=
  av_prove_summary env (summs := avBaseSumms) avNielsAddSummary 404 rfl rfl (by decide) (by decide)
    (avBaseSumms_sound env) (by decide +kernel)

public theorem av_niels_sub_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avNielsSubSummary :=
  av_prove_summary env (summs := avBaseSumms) avNielsSubSummary 403 rfl rfl (by decide) (by decide)
    (avBaseSumms_sound env) (by decide +kernel)

public theorem av_ext_to_niels_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avExtToNielsSummary :=
  av_prove_summary env (summs := avBaseSumms) avExtToNielsSummary 131 rfl rfl (by decide)
    (by decide) (avBaseSumms_sound env) (by decide +kernel)

public theorem av_tbl_build_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avTblBuildSummary :=
  av_prove_summary env
    (summs := avProjDoubleSummary :: avCompAsExtSummary :: avNielsAddSummary ::
              avExtToNielsSummary :: avBaseSumms)
    avTblBuildSummary 289 rfl rfl (by decide) (by decide)
    (fun s h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | rfl | rfl | hB
      · exact av_proj_double_sound env
      · exact av_comp_as_ext_sound env
      · exact av_niels_add_sound env
      · exact av_ext_to_niels_sound env
      · exact avBaseSumms_sound env s hB)
    (by decide +kernel)

private def swCk1_pc : BitVec 32 := 0x6000e636#32
private def swCk1_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 1056)]
private def swCk1_stk : List (Nat × AvVal) :=
  [(352, .argPtr 0 0), (371, .symCal .s11), (372, .symCal .s10), (373, .symCal .s9),
   (374, .symCal .s8), (375, .symCal .s7), (376, .symCal .s6), (377, .symCal .s5),
   (378, .symCal .s4), (379, .symCal .s3), (380, .symCal .s2), (381, .symCal .s1),
   (382, .symCal .s0), (383, .symRa)]
private def swCk1_st : AvState :=
  ⟨swCk1_pc, false, avMkRegs swCk1_regs, avMkStk swCk1_stk⟩

private def swCk2_pc : BitVec 32 := 0x6000eadc#32
private def swCk2_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 1056), (.t2, .lit 0x1de73596#32), (.s3, .lit 0x009318d2#32),
   (.s5, .lit 0x1cf5d3ed#32), (.s7, .lit 0x0000014d#32), (.s11, .lit 0x1df3bd45#32),
   (.t4, .lit 0x1fffffff#32), (.t6, .lit 0x12547e1b#32)]
private def swCk2_stk : List (Nat × AvVal) :=
  [(309, .lit 0x009318d2#32), (310, .lit 0x1fffffff#32), (311, .lit 0x12547e1b#32),
   (318, .lit 0x1de73596#32), (319, .lit 0x1cf5d3ed#32), (352, .argPtr 0 0), (371, .symCal .s11),
   (372, .symCal .s10), (373, .symCal .s9), (374, .symCal .s8), (375, .symCal .s7),
   (376, .symCal .s6), (377, .symCal .s5), (378, .symCal .s4), (379, .symCal .s3),
   (380, .symCal .s2), (381, .symCal .s1), (382, .symCal .s0), (383, .symRa)]
private def swCk2_st : AvState :=
  ⟨swCk2_pc, false, avMkRegs swCk2_regs, avMkStk swCk2_stk⟩

private def swCk3_pc : BitVec 32 := 0x6000efa6#32
private def swCk3_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 1056), (.t2, .lit 0x1de73596#32), (.s6, .lit 0x12547e1b#32),
   (.s11, .lit 0x1df3bd45#32), (.t6, .lit 0x1fffffff#32)]
private def swCk3_stk : List (Nat × AvVal) :=
  [(309, .lit 0x009318d2#32), (310, .lit 0x1fffffff#32), (311, .lit 0x12547e1b#32),
   (318, .lit 0x1de73596#32), (319, .lit 0x1cf5d3ed#32), (352, .argPtr 0 0), (371, .symCal .s11),
   (372, .symCal .s10), (373, .symCal .s9), (374, .symCal .s8), (375, .symCal .s7),
   (376, .symCal .s6), (377, .symCal .s5), (378, .symCal .s4), (379, .symCal .s3),
   (380, .symCal .s2), (381, .symCal .s1), (382, .symCal .s0), (383, .symRa)]
private def swCk3_st : AvState :=
  ⟨swCk3_pc, false, avMkRegs swCk3_regs, avMkStk swCk3_stk⟩

private theorem sw_ck1 :
    (avRun (avCfgOfSummary avScalarWideSummary) avBaseSumms isCryptoPcB 390
      (avInitOfSummary avScalarWideSummary)).map
      (fun s => avStateCovers s swCk1_pc false swCk1_regs swCk1_stk) = some true := by
  decide +kernel

private theorem sw_ck2 :
    (avRun (avCfgOfSummary avScalarWideSummary) avBaseSumms isCryptoPcB 390 swCk1_st).map
      (fun s => avStateCovers s swCk2_pc false swCk2_regs swCk2_stk) = some true := by
  decide +kernel

private theorem sw_ck3 :
    (avRun (avCfgOfSummary avScalarWideSummary) avBaseSumms isCryptoPcB 390 swCk2_st).map
      (fun s => avStateCovers s swCk3_pc false swCk3_regs swCk3_stk) = some true := by
  decide +kernel

private theorem sw_ck4 :
    (avRun (avCfgOfSummary avScalarWideSummary) avBaseSumms isCryptoPcB 382 swCk3_st).map
      (avCheckReturn avScalarWideSummary.stkNeed) = some true := by decide +kernel

public theorem av_scalar_wide_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avScalarWideSummary :=
  av_prove_summary_cont env avScalarWideSummary rfl rfl (by decide) (by decide)
    fun hE hCfg hInv hM0 => by
      have hS := avBaseSumms_sound env (x := x)
      obtain ⟨_, _, hB1, hL1, hI1, hN1, hP1, hM1⟩ :=
        avRun_checkpoint_step env hE hS hInv hM0 (hCfg.symm ▸ sw_ck1)
      obtain ⟨_, _, hB2, hL2, hI2, hN2, hP2, hM2⟩ :=
        avRun_checkpoint_trans env hE hS hB1 hL1 hI1 hN1 hP1 hM1 (hCfg.symm ▸ sw_ck2)
      obtain ⟨_, _, hB3, hL3, hI3, hN3, hP3, hM3⟩ :=
        avRun_checkpoint_trans env hE hS hB2 hL2 hI2 hN2 hP2 hM2 (hCfg.symm ▸ sw_ck3)
      exact avRun_finish_trans env hE hS hB3 hL3 hI3 hN3 hP3 hM3 (hCfg.symm ▸ sw_ck4)

public theorem av_scalar_sub_l_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avScalarSubLSummary :=
  av_prove_summary env (summs := []) avScalarSubLSummary 447 rfl rfl (by decide) (by decide)
    (fun _ h => by cases h) (by decide +kernel)

public theorem av_scalar_to_bytes_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avScalarToBytesSummary :=
  av_prove_summary env (summs := []) avScalarToBytesSummary 104 rfl rfl (by decide) (by decide)
    (fun _ h => by cases h) (by decide +kernel)

public theorem av_small_order_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avSmallOrderSummary :=
  av_prove_summary env
    (summs := avProjAsExtSummary :: avCompAsExtSummary :: avProjDoubleSummary :: avBaseSumms)
    avSmallOrderSummary 133 rfl rfl (by decide) (by decide)
    (fun s h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | rfl | hB
      · exact av_proj_as_ext_sound env
      · exact av_comp_as_ext_sound env
      · exact av_proj_double_sound env
      · exact avBaseSumms_sound env s hB)
    (by decide +kernel)

private def tfSumms : List AvSummary :=
  [avBlackBoxSummary, avMemcpyAlSummary, avMemsetAlSummary]

private def tfCk1_pc : BitVec 32 := 0x60011ea0#32
private def tfCk1_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 96), (.t0, .lit 0x1a617303#32), (.a6, .lit 0x0f7c098c#32),
   (.a7, .lit 0x16793167#32), (.s3, .lit 0x2f7c098b#32), (.s4, .lit 0x314df9ec#32),
   (.s7, .spOff 552), (.s8, .lit 0x1fffffff#32), (.s9, .lit 0x3a617302#32),
   (.s10, .lit 0x1ffd656e#32), (.s11, .lit 0x16893166#32)]
private def tfCk1_stk : List (Nat × AvVal) :=
  [(24, .argPtr 1 32), (25, .argPtr 1 0), (102, .argPtr 0 0), (155, .symCal .s11),
   (156, .symCal .s10), (157, .symCal .s9), (158, .symCal .s8), (159, .symCal .s7),
   (160, .symCal .s6), (161, .symCal .s5), (162, .symCal .s4), (163, .symCal .s3),
   (164, .symCal .s2), (165, .symCal .s1), (166, .symCal .s0), (167, .symRa)]
private def tfCk1_st : AvState :=
  ⟨tfCk1_pc, false, avMkRegs tfCk1_regs, avMkStk tfCk1_stk⟩

private def tfCk2_pc : BitVec 32 := 0x60012382#32
private def tfCk2_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 96), (.a3, .lit 0x1de73596#32), (.s7, .spOff 552)]
private def tfCk2_stk : List (Nat × AvVal) :=
  [(24, .argPtr 1 32), (25, .argPtr 1 0), (29, .lit 0x1fffffff#32), (56, .lit 0x009318d2#32),
   (65, .lit 0x1de73596#32), (102, .argPtr 0 0), (103, .lit 0x1cf5d3ed#32),
   (105, .lit 0x12547e1b#32), (155, .symCal .s11), (156, .symCal .s10), (157, .symCal .s9),
   (158, .symCal .s8), (159, .symCal .s7), (160, .symCal .s6), (161, .symCal .s5),
   (162, .symCal .s4), (163, .symCal .s3), (164, .symCal .s2), (165, .symCal .s1),
   (166, .symCal .s0), (167, .symRa)]
private def tfCk2_st : AvState :=
  ⟨tfCk2_pc, false, avMkRegs tfCk2_regs, avMkStk tfCk2_stk⟩

private def tfCk3_pc : BitVec 32 := 0x60012876#32
private def tfCk3_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x1de73596#32), (.sp, .spOff 96), (.s2, .lit 0x1fffffff#32), (.s7, .spOff 552),
   (.s9, .lit 0x1df3bd45#32), (.s11, .lit 0x12547e1b#32), (.t5, .lit 0x009318d2#32),
   (.t6, .lit 0x1cf5d3ed#32)]
private def tfCk3_stk : List (Nat × AvVal) :=
  [(24, .argPtr 1 32), (25, .argPtr 1 0), (29, .lit 0x1fffffff#32), (56, .lit 0x009318d2#32),
   (64, .lit 0x1df3bd45#32), (65, .lit 0x1de73596#32), (102, .argPtr 0 0),
   (103, .lit 0x1cf5d3ed#32), (105, .lit 0x12547e1b#32), (155, .symCal .s11),
   (156, .symCal .s10), (157, .symCal .s9), (158, .symCal .s8), (159, .symCal .s7),
   (160, .symCal .s6), (161, .symCal .s5), (162, .symCal .s4), (163, .symCal .s3),
   (164, .symCal .s2), (165, .symCal .s1), (166, .symCal .s0), (167, .symRa)]
private def tfCk3_st : AvState :=
  ⟨tfCk3_pc, false, avMkRegs tfCk3_regs, avMkStk tfCk3_stk⟩

private def tfCk4_pc : BitVec 32 := 0x6000df76#32
private def tfCk4_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 16), (.s0, .spOff 60), (.s1, .spOff 488), (.a1, .lit 0x600169a0#32),
   (.s2, .spOff 584), (.s3, .spOff 64), (.s5, .lit 0x1fffffff#32), (.s7, .spOff 552),
   (.s11, .lit 0x12547e1b#32)]
private def tfCk4_stk : List (Nat × AvVal) :=
  [(20, .lit 0x1fffffff#32), (22, .spOff 456), (23, .lit 0x60012c20#32), (24, .argPtr 1 32),
   (25, .argPtr 1 0), (29, .lit 0x1fffffff#32), (56, .lit 0x009318d2#32),
   (64, .lit 0x1df3bd45#32), (65, .lit 0x1de73596#32), (102, .argPtr 0 0),
   (103, .lit 0x1cf5d3ed#32), (105, .lit 0x12547e1b#32), (155, .symCal .s11),
   (156, .symCal .s10), (157, .symCal .s9), (158, .symCal .s8), (159, .symCal .s7),
   (160, .symCal .s6), (161, .symCal .s5), (162, .symCal .s4), (163, .symCal .s3),
   (164, .symCal .s2), (165, .symCal .s1), (166, .symCal .s0), (167, .symRa)]
private def tfCk4_st : AvState :=
  ⟨tfCk4_pc, false, avMkRegs tfCk4_regs, avMkStk tfCk4_stk⟩

private def tfCk5_pc : BitVec 32 := 0x60012c5c#32
private def tfCk5_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 96), (.s0, .spOff 464), (.s2, .spOff 488), (.s7, .spOff 560),
   (.s11, .lit 0x12547e1b#32)]
private def tfCk5_stk : List (Nat × AvVal) :=
  [(16, .spOff 552), (24, .argPtr 1 32), (25, .argPtr 1 0), (29, .lit 0x1fffffff#32),
   (56, .lit 0x009318d2#32), (64, .lit 0x1df3bd45#32), (65, .lit 0x1de73596#32),
   (102, .argPtr 0 0), (103, .lit 0x1cf5d3ed#32), (105, .lit 0x12547e1b#32), (155, .symCal .s11),
   (156, .symCal .s10), (157, .symCal .s9), (158, .symCal .s8), (159, .symCal .s7),
   (160, .symCal .s6), (161, .symCal .s5), (162, .symCal .s4), (163, .symCal .s3),
   (164, .symCal .s2), (165, .symCal .s1), (166, .symCal .s0), (167, .symRa)]
private def tfCk5_st : AvState :=
  ⟨tfCk5_pc, false, avMkRegs tfCk5_regs, avMkStk tfCk5_stk⟩

private def tfCk6_pc : BitVec 32 := 0x60012c88#32
private def tfCk6_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 96), (.s0, .argPtr 0 0), (.a0, .lit 0x00000001#32), (.s2, .spOff 488),
   (.s7, .spOff 584), (.s11, .lit 0x12547e1b#32)]
private def tfCk6_stk : List (Nat × AvVal) :=
  [(16, .spOff 552), (24, .argPtr 1 32), (25, .argPtr 1 0), (29, .lit 0x1fffffff#32),
   (56, .lit 0x009318d2#32), (64, .lit 0x1df3bd45#32), (65, .lit 0x1de73596#32),
   (102, .argPtr 0 0), (103, .lit 0x1cf5d3ed#32), (105, .lit 0x12547e1b#32), (155, .symCal .s11),
   (156, .symCal .s10), (157, .symCal .s9), (158, .symCal .s8), (159, .symCal .s7),
   (160, .symCal .s6), (161, .symCal .s5), (162, .symCal .s4), (163, .symCal .s3),
   (164, .symCal .s2), (165, .symCal .s1), (166, .symCal .s0), (167, .symRa)]
private def tfCk6_st : AvState :=
  ⟨tfCk6_pc, false, avMkRegs tfCk6_regs, avMkStk tfCk6_stk⟩

private theorem tf_ck1 :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 420
      (avInitOfSummary avTryFromSummary)).map
      (fun s => avStateCovers s tfCk1_pc false tfCk1_regs tfCk1_stk) = some true := by
  decide +kernel

private theorem tf_ck2 :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 420 tfCk1_st).map
      (fun s => avStateCovers s tfCk2_pc false tfCk2_regs tfCk2_stk) = some true := by
  decide +kernel

private theorem tf_ck3 :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 420 tfCk2_st).map
      (fun s => avStateCovers s tfCk3_pc false tfCk3_regs tfCk3_stk) = some true := by
  decide +kernel

private theorem tf_ck4 :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 420 tfCk3_st).map
      (fun s => avStateCovers s tfCk4_pc false tfCk4_regs tfCk4_stk) = some true := by
  decide +kernel

private theorem tf_ck5 :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 420 tfCk4_st).map
      (fun s => avStateCovers s tfCk5_pc false tfCk5_regs tfCk5_stk) = some true := by
  decide +kernel

private theorem tf_ck6 :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 398 tfCk5_st).map
      (fun s => avStateCovers s tfCk6_pc false tfCk6_regs tfCk6_stk) = some true := by
  decide +kernel

private theorem tf_armT :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 16
      { tfCk6_st with pc := 0x6001_2cc0#32 }).map
      (avCheckReturn avTryFromSummary.stkNeed) = some true := by decide +kernel

private theorem tf_armF :
    (avRun (avCfgOfSummary avTryFromSummary) tfSumms isCryptoPcB 299
      { tfCk6_st with pc := 0x6001_2c8c#32 }).map
      (avCheckReturn avTryFromSummary.stkNeed) = some true := by decide +kernel

public theorem av_try_from_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avTryFromSummary :=
  av_prove_branch_summary_cont env (summs := tfSumms) avTryFromSummary tfCk6_st 16 299
    0x6001_2c88#32 0x6001_2cc0#32 0x6001_2c8c#32 4 .a1 .a0 56 false
    rfl rfl (by decide) (by decide)
    (fun s h => by
      simp only [tfSumms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact av_black_box_sound env
      · exact av_memcpy_aligned_sound env
      · exact av_memset_aligned_sound env)
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (fun hE hCfg hInv hM0 => by
      have hS : ∀ s ∈ tfSumms, AvSummarySound env x (fun p => isCryptoPcB p = true) s := by
        intro s h; simp only [tfSumms, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact av_black_box_sound env
        · exact av_memcpy_aligned_sound env
        · exact av_memset_aligned_sound env
      obtain ⟨_, _, hB1, hL1, hI1, hN1, hP1, hM1⟩ :=
        avRun_checkpoint_step env hE hS hInv hM0 (hCfg.symm ▸ tf_ck1)
      obtain ⟨_, _, hB2, hL2, hI2, hN2, hP2, hM2⟩ :=
        avRun_checkpoint_trans env hE hS hB1 hL1 hI1 hN1 hP1 hM1 (hCfg.symm ▸ tf_ck2)
      obtain ⟨_, _, hB3, hL3, hI3, hN3, hP3, hM3⟩ :=
        avRun_checkpoint_trans env hE hS hB2 hL2 hI2 hN2 hP2 hM2 (hCfg.symm ▸ tf_ck3)
      obtain ⟨_, _, hB4, hL4, hI4, hN4, hP4, hM4⟩ :=
        avRun_checkpoint_trans env hE hS hB3 hL3 hI3 hN3 hP3 hM3 (hCfg.symm ▸ tf_ck4)
      obtain ⟨_, _, hB5, hL5, hI5, hN5, hP5, hM5⟩ :=
        avRun_checkpoint_trans env hE hS hB4 hL4 hI4 hN4 hP4 hM4 (hCfg.symm ▸ tf_ck5)
      exact avRun_checkpoint_trans env hE hS hB5 hL5 hI5 hN5 hP5 hM5 (hCfg.symm ▸ tf_ck6))
    tf_armT tf_armF

/-! ## 5. `memcmp` (`0x6001_3dd4`) Avoidance & All-12 `rvCalleeSaved` Preservation -/

public theorem fiveCore_memcmp_avoid (env : MmioEnv 32) {x : BitVec 32}
    (st : MmioState 32) (p0 p1 ra : BitVec 32) (len : Nat)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_3dd4#32)
    (hA0 : st.mach.data.regs.get .a0 = p0) (hA1 : st.mach.data.regs.get .a1 = p1)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 len)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hP0 : InSramSpan p0 len ∨ InBoot0RomSpan p0 len)
    (hP1 : InSramSpan p1 len ∨ InBoot0RomSpan p1 len) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) := by
  have hd0 : boot0FetchDecode 0x6001_3dd4#32 = some (2, ⟨.BEQ .a2 .x0 (.int64 22)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd1 : boot0FetchDecode 0x6001_3dd6#32 = some (4, ⟨.LBU .a3 ⟨.a0, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd2 : boot0FetchDecode 0x6001_3dda#32 = some (4, ⟨.LBU .a4 ⟨.a1, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd3 : boot0FetchDecode 0x6001_3dde#32 = some (4, ⟨.BNE .a3 .a4 (.int64 16)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd4 : boot0FetchDecode 0x6001_3de2#32 = some (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd5 : boot0FetchDecode 0x6001_3de4#32 = some (2, ⟨.ADDI .a1 .a1 (.int64 1)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd6 : boot0FetchDecode 0x6001_3de6#32 = some (2, ⟨.ADDI .a0 .a0 (.int64 1)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd7 : boot0FetchDecode 0x6001_3de8#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-18))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd8 : boot0FetchDecode 0x6001_3dea#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 0)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd9 : boot0FetchDecode 0x6001_3dec#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdA : boot0FetchDecode 0x6001_3dee#32 = some (4, ⟨.SUB .a0 .a3 .a4⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdB : boot0FetchDecode 0x6001_3df2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hP0Nw : p0.toNat + len < 2 ^ 32 := by
    rcases hP0 with h | h
    · exact Nat.lt_of_le_of_lt h.2 vc_sram_top_lt
    · exact Nat.lt_of_le_of_lt h.2 vc_rom_top_lt
  have hP1Nw : p1.toNat + len < 2 ^ 32 := by
    rcases hP1 with h | h
    · exact Nat.lt_of_le_of_lt h.2 vc_sram_top_lt
    · exact Nat.lt_of_le_of_lt h.2 vc_rom_top_lt
  have hRetZero : ∀ s : MmioState 32, s.mach.pc = pc64 0x6001_3dea#32 →
      s.mach.data.regs.get .ra = ra →
      ∃ s', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 2 s s' ∧
        s'.mmioLog = s.mmioLog ∧ s'.mach.data.dmem = s.mach.data.dmem ∧
        s'.mach.pc = pc64 ra ∧
        (∀ r, r ≠ .a0 → s'.mach.data.regs.get r = s.mach.data.regs.get r) := by
    intro s hP hR
    obtain ⟨s1, st1, l1, pc1, d1, r1⟩ := vc_step_alu env hP hd8 (Or.inl ⟨.x0, 0, rfl, rfl⟩)
    obtain ⟨s2, st2, pc2, d2, r2, _, l2, _⟩ := boot0Step_jalr_ex (env := env) (st := s1) pc1 hd9
      (tgt := ra) (by
        rw [r1, regFile_get_set_of_ne _ (by decide), hR,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          vc_ra_even hRaAl]) hRaAl
    exact ⟨s2, vc_b_tr (vc_boot0_step_avoids hP (by decide) st1)
      (vc_boot0_step_avoids pc1 (by decide) st2), l2.trans l1, d2.trans d1, pc2,
      fun r hr => by rw [r2, regFile_set_x0, r1, regFile_get_set_of_ne _ hr.symm]⟩
  have hNeg1 : (-1 : Int64).toBitVec.setWidth 32 = 0xFFFF_FFFF#32 := by decide
  have hPBack : (0x6001_3de8#32 + (-18 : Int64).toBitVec.setWidth 32) = 0x6001_3dd6#32 := by decide
  have hLoop : ∀ (k : Nat) (s : MmioState 32), 0 < k → k ≤ len →
      s.mach.data.dmem = st.mach.data.dmem → s.mach.pc = pc64 0x6001_3dd6#32 →
      s.mach.data.regs.get .a0 = p0 + BitVec.ofNat 32 (len - k) →
      s.mach.data.regs.get .a1 = p1 + BitVec.ofNat 32 (len - k) →
      s.mach.data.regs.get .a2 = BitVec.ofNat 32 k → s.mach.data.regs.get .ra = ra →
      ∃ n s', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n s s' ∧
        s'.mmioLog = s.mmioLog ∧ s'.mach.data.dmem = st.mach.data.dmem ∧ s'.mach.pc = pc64 ra ∧
        (∀ r, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 →
          s'.mach.data.regs.get r = s.mach.data.regs.get r) := by
    intro k; induction k with
    | zero => intro _ hP; exact absurd hP (Nat.lt_irrefl 0)
    | succ m ih =>
      intro s _ hLe hDm hP hA0S hA1S hA2S hRaS
      have hOffLe : len - (m + 1) + 1 ≤ len := by rw [vc_sub_step1 hLe]; exact Nat.sub_le len m
      have hOffLe0 : len - (m + 1) ≤ len := Nat.le_trans (Nat.le_add_right _ 1) hOffLe
      have h0To : (p0 + BitVec.ofNat 32 (len - (m + 1))).toNat = p0.toNat + (len - (m + 1)) :=
        vc_bv32_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe0 _) hP0Nw)
      have h1To : (p1 + BitVec.ofNat 32 (len - (m + 1))).toNat = p1.toNat + (len - (m + 1)) :=
        vc_bv32_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe0 _) hP1Nw)
      have hR0 : ∃ raw,
        Mem.loadInt s.mach.data.dmem (p0 + BitVec.ofNat 32 (len - (m + 1))) 1 = some raw := by
        rw [hDm]; rcases hP0 with h | h
        · exact vc_loadInt_sram hInv.2.1 (vc_sram_sub h h0To hOffLe)
        · exact vc_loadInt_rom hInv (vc_rom_sub h h0To hOffLe)
      have hR1 : ∃ raw,
        Mem.loadInt s.mach.data.dmem (p1 + BitVec.ofNat 32 (len - (m + 1))) 1 = some raw := by
        rw [hDm]; rcases hP1 with h | h
        · exact vc_loadInt_sram hInv.2.1 (vc_sram_sub h h1To hOffLe)
        · exact vc_loadInt_rom hInv (vc_rom_sub h h1To hOffLe)
      obtain ⟨raw0, hRaw0⟩ := hR0; obtain ⟨raw1, hRaw1⟩ := hR1
      obtain ⟨s1, st1, l1, pc1, d1, r1⟩ := vc_step_lbu env hP hd1
        (by
          rw [hA0S, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]; exact hRaw0)
      obtain ⟨s2, st2, l2, pc2, d2, r2⟩ := vc_step_lbu env pc1 hd2
        (by rw [d1, r1, regFile_get_set_of_ne _ (by decide), hA1S,
                show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
                  BitVec.add_zero]; exact hRaw1)
      let neq := (s2.mach.data.regs.get .a3 != s2.mach.data.regs.get .a4)
      obtain ⟨s3, st3, l3, pc3, d3, r3⟩ := vc_step_br env pc2 hd3 (cond := neq)
        (by cases neq <;> decide) (Or.inr (Or.inl ⟨.a3, .a4, rfl, rfl⟩))
      have hB3 := vc_b_tr (vc_boot0_step_avoids hP (by decide) st1)
        (vc_b_tr (vc_boot0_step_avoids pc1 (by decide) st2)
          (vc_boot0_step_avoids pc2 (by decide) st3))
      cases hNeq : neq with
      | true =>
        have hPc3' : s3.mach.pc = pc64 0x6001_3dee#32 := by rw [hNeq] at pc3; exact pc3
        obtain ⟨s4, st4, l4, pc4, d4, r4⟩ := vc_step_alu env hPc3' hdA
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.a3, .a4, rfl, rfl⟩))))))
        have hRa4 : s4.mach.data.regs.get .ra = ra := by
          rw [r4, regFile_get_set_of_ne _ (by decide), r3, r2, regFile_get_set_of_ne _ (by decide),
              r1, regFile_get_set_of_ne _ (by decide), hRaS]
        obtain ⟨s5, st5, pc5, d5, r5, _, l5, _⟩ := boot0Step_jalr_ex (env := env) (st := s4) pc4 hdB
          (tgt := ra) (by
            rw [hRa4, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero, vc_ra_even hRaAl]) hRaAl
        exact ⟨_, s5, vc_b_tr hB3 (vc_b_tr (vc_boot0_step_avoids hPc3' (by decide) st4)
          (vc_boot0_step_avoids pc4 (by decide) st5)),
          by rw [l5, l4, l3, l2, l1], by rw [d5, d4, d3, d2, d1, hDm], pc5,
          fun r h0 h1 h2 h3 h4 => by
            rw [r5, regFile_set_x0, r4, regFile_get_set_of_ne _ h0.symm, r3, r2,
                regFile_get_set_of_ne _ h4.symm, r1, regFile_get_set_of_ne _ h3.symm]⟩
      | false =>
        have hPc3' : s3.mach.pc = pc64 0x6001_3de2#32 := by rw [hNeq] at pc3; exact pc3
        obtain ⟨s4, st4, l4, pc4, d4, r4⟩ := vc_step_alu env hPc3' hd4 (Or.inl ⟨.a2, -1, rfl, rfl⟩)
        obtain ⟨s5, st5, l5, pc5, d5, r5⟩ := vc_step_alu env pc4 hd5 (Or.inl ⟨.a1, 1, rfl, rfl⟩)
        obtain ⟨s6, st6, l6, pc6, d6, r6⟩ := vc_step_alu env pc5 hd6 (Or.inl ⟨.a0, 1, rfl, rfl⟩)
        have hA2_6 : s6.mach.data.regs.get .a2 = BitVec.ofNat 32 m := by
          rw [r6, regFile_get_set_of_ne _ (by decide), r5, regFile_get_set_of_ne _ (by decide),
              r4, regFile_get_set_same _ (by decide), r3, r2, regFile_get_set_of_ne _ (by decide),
              r1, regFile_get_set_of_ne _ (by decide), hA2S, hNeg1, BitVec.ofNat_add,
              BitVec.add_assoc, show BitVec.ofNat 32 1 + 0xFFFF_FFFF#32 = 0#32 by decide,
                BitVec.add_zero]
        have hA1_6 : s6.mach.data.regs.get .a1 = p1 + BitVec.ofNat 32 (len - m) := by
          rw [r6, regFile_get_set_of_ne _ (by decide), r5, regFile_get_set_same _ (by decide),
              r4, regFile_get_set_of_ne _ (by decide), r3, r2, regFile_get_set_of_ne _ (by decide),
              r1, regFile_get_set_of_ne _ (by decide), hA1S, BitVec.add_assoc,
              show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl,
                ← BitVec.ofNat_add, vc_sub_step1 hLe]
        have hA0_6 : s6.mach.data.regs.get .a0 = p0 + BitVec.ofNat 32 (len - m) := by
          rw [r6, regFile_get_set_same _ (by decide), r5, regFile_get_set_of_ne _ (by decide),
              r4, regFile_get_set_of_ne _ (by decide), r3, r2, regFile_get_set_of_ne _ (by decide),
              r1, regFile_get_set_of_ne _ (by decide), hA0S, BitVec.add_assoc,
              show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl,
                ← BitVec.ofNat_add, vc_sub_step1 hLe]
        have hNe6 : (s6.mach.data.regs.get .a2 != s6.mach.data.regs.get .x0) = decide (0 < m) := by
          rw [hA2_6, regFile_get_x0]; cases m with
          | zero => rfl
          | succ m' =>
            rw [decide_eq_true (Nat.succ_pos m'), bne_iff_ne]
            intro hEq; have hN := congrArg BitVec.toNat hEq
            have hMLt : m' + 1 < 2 ^ 32 :=
              Nat.lt_of_le_of_lt (Nat.le_of_succ_le hLe)
                (Nat.lt_of_le_of_lt (Nat.le_add_left len _) hP0Nw)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMLt] at hN
            exact Nat.succ_ne_zero m' hN
        obtain ⟨s7, st7, l7, pc7, d7, r7⟩ := vc_step_br env pc6 hd7 (cond := decide (0 < m))
          (by cases m with
              | zero => decide
              | succ _ => simp only [decide_eq_true (Nat.succ_pos _), ↓reduceIte]; decide)
          (Or.inr (Or.inl ⟨.a2, .x0, rfl, hNe6⟩))
        have hB7 := vc_b_tr hB3 (vc_b_tr (vc_boot0_step_avoids hPc3' (by decide) st4)
          (vc_b_tr (vc_boot0_step_avoids pc4 (by decide) st5)
            (vc_b_tr (vc_boot0_step_avoids pc5 (by decide) st6)
              (vc_boot0_step_avoids pc6 (by decide) st7))))
        have hReg7 : ∀ r, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 →
            s7.mach.data.regs.get r = s.mach.data.regs.get r := fun r h0 h1 h2 h3 h4 => by
          rw [r7, r6, regFile_get_set_of_ne _ h0.symm, r5, regFile_get_set_of_ne _ h1.symm,
              r4, regFile_get_set_of_ne _ h2.symm, r3, r2, regFile_get_set_of_ne _ h4.symm,
              r1, regFile_get_set_of_ne _ h3.symm]
        cases m with
        | zero =>
          obtain ⟨sF, hBF, lF, dF, pcF, hRegF⟩ := hRetZero s7 pc7
            (by rw [hReg7 .ra (by decide) (by decide) (by decide) (by decide) (by decide), hRaS])
          exact ⟨_, sF, vc_b_tr hB7 hBF, lF.trans (by rw [l7, l6, l5, l4, l3, l2, l1]),
            dF.trans (by rw [d7, d6, d5, d4, d3, d2, d1, hDm]), pcF,
            fun r h0 h1 h2 h3 h4 => (hRegF r h0).trans (hReg7 r h0 h1 h2 h3 h4)⟩
        | succ m' =>
          have hPc7' : s7.mach.pc = pc64 0x6001_3dd6#32 := by
            have hT : decide (0 < m' + 1) = true := decide_eq_true (Nat.succ_pos m')
            rw [hT] at pc7
            exact pc7.trans (by
              simp only [↓reduceIte,
                show (0x6001_3de2#32 + BitVec.ofNat 32 2 + BitVec.ofNat 32 2 + BitVec.ofNat 32 2) =
                  0x6001_3de8#32 by decide, hPBack])
          obtain ⟨nR, sF, hBR, lR, dR, pcF, hRegR⟩ :=
            ih s7 (Nat.succ_pos m') (Nat.le_of_succ_le hLe)
              (by rw [d7, d6, d5, d4, d3, d2, d1, hDm]) hPc7'
              (by rw [r7]; exact hA0_6) (by rw [r7]; exact hA1_6) (by rw [r7]; exact hA2_6)
              (by rw [hReg7 .ra (by decide) (by decide) (by decide) (by decide) (by decide), hRaS])
          exact ⟨_, sF, vc_b_tr hB7 hBR, lR.trans (by rw [l7, l6, l5, l4, l3, l2, l1]), dR, pcF,
            fun r h0 h1 h2 h3 h4 => (hRegR r h0 h1 h2 h3 h4).trans (hReg7 r h0 h1 h2 h3 h4)⟩
  have hEq0 : (st.mach.data.regs.get .a2 == st.mach.data.regs.get .x0) = decide (len = 0) := by
    rw [hA2, regFile_get_x0]; cases len with
    | zero => rfl
    | succ l' =>
      rw [decide_eq_false (Nat.succ_ne_zero l'), beq_eq_false_iff_ne]
      intro hEq; have hN := congrArg BitVec.toNat hEq
      have hLLt : l' + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left (l' + 1) _) hP0Nw
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLLt] at hN
      exact Nat.succ_ne_zero l' hN
  obtain ⟨s0, st0, l0, pc0, d0, r0⟩ := vc_step_br env hPc hd0 (cond := decide (len = 0))
    (by cases len with
        | zero => decide
        | succ l' =>
            simp only [decide_eq_false (Nat.succ_ne_zero l'), Bool.false_eq_true,
            ↓reduceIte]; decide)
    (Or.inl ⟨.a2, .x0, rfl, hEq0⟩)
  cases len with
  | zero =>
    obtain ⟨sF, hBF, lF, dF, pcF, hRegF⟩ := hRetZero s0 pc0 (by rw [r0]; exact hRa)
    refine ⟨_, sF, vc_b_tr (vc_boot0_step_avoids hPc (by decide) st0) hBF,
      lF.trans l0, dF.trans d0, pcF, by rw [hRegF .sp (by decide), r0], fun r hr => ?_⟩
    have hNe : r ≠ .a0 := by
      simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    rw [hRegF r hNe, r0]
  | succ l' =>
    have hPc0' : s0.mach.pc = pc64 0x6001_3dd6#32 := by
      simpa [decide_eq_false (Nat.succ_ne_zero l')] using pc0
    obtain ⟨nR, sF, hBR, lR, dR, pcF, hRegR⟩ := hLoop (l' + 1) s0 (Nat.succ_pos _) (Nat.le_refl _)
      d0 hPc0' (by rw [r0, hA0, Nat.sub_self]; exact (BitVec.add_zero _).symm)
      (by rw [r0, hA1, Nat.sub_self]; exact (BitVec.add_zero _).symm)
      (by rw [r0]; exact hA2) (by rw [r0]; exact hRa)
    refine ⟨_, sF, vc_b_tr (vc_boot0_step_avoids hPc (by decide) st0) hBR, lR.trans l0, dR, pcF,
      by rw [hRegR .sp (by decide) (by decide) (by decide) (by decide) (by decide), r0], fun r hr =>
        ?_⟩
    have hNot : r ≠ .a0 ∧ r ≠ .a1 ∧ r ≠ .a2 ∧ r ≠ .a3 ∧ r ≠ .a4 := by
      simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    rw [hRegR r hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2.1 hNot.2.2.2.2, r0]

/-! ## 6. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.av_try_from_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms av_try_from_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_memcmp_avoid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_memcmp_avoid

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vc_memcpy_aligned_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vc_memcpy_aligned_exact

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
