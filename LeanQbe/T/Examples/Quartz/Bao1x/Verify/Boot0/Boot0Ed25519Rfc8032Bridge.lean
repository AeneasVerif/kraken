/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ValidateSound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519OuterWrappers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashProof
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RFC 8032 `SigCheckRunContract` Bridge (`validate_image` ↔ Phase-2B Machine-Code Proofs)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Rfc8032Bridge`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` bridge connecting `Boot0ValidateSound.sigCheckCallContract_mk_rfc8032` directly
to the verified RV32IMAC machine-code proofs on `bao1x-boot0.img`:
1. **Map-Carving, Layout & Message Preservation (`layoutPreservingFrame_of_sram_carve`,
   `msgPreservingFrame_of_sram_carve`):**
   Carves disjoint SRAM, `.rodata`, `VerifyingKey`, `Sha512`, and signature spans out of any
   `ValidLeafCallFrame` memory, discharging `LayoutPreservingFrame` and read-only
   `MsgPreservingFrame` (allowing `msgPtr` to alias read-only `vkPtr`/`sigPtr`/`.rodata`, closing
   Audit R92 `P1-8(b)`) with ZERO extra assumptions.
2. **Obligation 1 (`PC_VERIFYING_KEY_NEW` = `0x6001_1232`):**
   `bao1xBoot0_rfc8032_obligation1_decompress_exec` executes `bao1xBoot0_decompress_correct` with
   zero cryptographic assumptions (given `InSramSpan (spVal + 1040#32) 164`), certifying full
   `MemHasExtPoint160` (all 40 limbs `< 2^26`, closing Audit R92 `P1-8(a)`);
   `bao1xBoot0_rfc8032_obligation1_decompress` bridges to `hRun.stFromRet` using `hOutSram` and
   `hFromFirstRet`.
3. **Obligation 2 (`PC_VERIFY_PREHASHED` = `0x6000_6c72`):**
   `combohashPrehashedConsistent_to_prehashedMmio` bridges `Boot0ValidateSound`'s hardware-faithful
   `CombohashPrehashedConsistent` (`(+4, +0)` pair readout for `Sha512::finalize` + ascending
   `+0..+60` readout for `verify_raw`, closing Audit R92 `P1-8(c)`) directly into
   `bao1xBoot0_verify_prehashed_sound`, parameterized over trace-scoped `VerifyRawContract`,
   `CombohashDoneLiveness`, and multi-call-safe event-count-scoped `hFirstRet`
   (`R94 P1-1`).
4. **Obligation 3 (`PC_VERIFY_STRICT` = `0x6001_3816`) & Finale Assembly:**
   `bao1xBoot0_rfc8032_obligation3_verifyStrict` and
   `bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw` assemble `SigCheckRunContract` for
   `rfc8032Ed25519phOracle` given `vr : VerifyRawContract env` (`stackWords ≤ 3992`),
   `CombohashDoneLiveness env`, `InSramSpan spVal 1352`, `hMsgNoWrap`, and the 3
   `mmioLog`/`sp`-scoped `FirstReturnSteps` premises (`hFromFirstRet`, `hPhFirstRet`, `hStFirstRet`,
   closing Audit R94 `P1-1` & `P2-2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha256

public section

/-! ## 1. Universal Map-Carving, Layout/Msg Preservation, & `NormalReturnSteps` Bridge -/

/-- Two non-wrapping address intervals `[a1, a1 + n1)` and `[a2, a2 + n2)` are disjoint. -/
@[expose] def DisjointSpan (a1 : BitVec 32) (n1 : Nat) (a2 : BitVec 32) (n2 : Nat) : Prop :=
  a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat

/-- Direct 1-line bridge from `Boot0ValidateSound.NormalReturnSteps` to
`Boot0Ed25519OuterBase.FirstReturnSteps`. -/
private theorem normalReturnSteps_to_firstReturnSteps {env : MmioEnv 32} {n : Nat}
    {entryPc retPc : BitVec 32} {stCall stRet : MmioState 32}
    (h : NormalReturnSteps env n entryPc retPc stCall stRet) :
    FirstReturnSteps env n retPc stCall stRet :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.1, fun j hj sj hsj => (h.2.2.2.2.2.2.2 j hj sj hsj).1⟩

private theorem bv32_isAligned_w32_mod4 {a : BitVec 32} (h : isAligned .W32 a = true) :
    a.toNat % 4 = 0 := by
  unfold isAligned at h
  have hEq : a.extractLsb' 0 2 = 0#2 := beq_iff_eq.mp h
  have hN := congrArg BitVec.toNat hEq
  rw [BitVec.extractLsb'_toNat] at hN
  simpa using hN

private theorem nat_succ_le_of_lt_ne {a b : Nat} (h1 : a ≤ b) (h2 : b ≠ a) : a + 1 ≤ b :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 h2.symm)
private theorem nat_not_succ_le_of_not_le {a b : Nat} (h : ¬ a ≤ b) : ¬ a + 1 ≤ b :=
  fun h1 => h (Nat.le_trans (Nat.le_succ a) h1)
private theorem nat_lt_pow32_of_sram {a : BitVec 32} {n : Nat} (h : InSramSpan a n) :
    a.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt h.2 (by decide : SRAM_TOP.toNat < 2 ^ 32)
private theorem nat_le_pow32_of_sram {a : BitVec 32} {n : Nat} (h : InSramSpan a n) :
    a.toNat + n ≤ 2 ^ 32 := Nat.le_of_lt (nat_lt_pow32_of_sram h)
private theorem nat_mul4_le_of_lt {i n : Nat} (hi : i < n) : 4 * i + 4 ≤ 4 * n :=
  (Nat.mul_succ 4 i).symm ▸ Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hi)
private theorem nat_le_of_eq_add {a b c d : Nat} (h1 : a ≤ b) (h2 : d = b + c) : a ≤ d :=
  h2 ▸ Nat.le_trans h1 (Nat.le_add_right b c)
private theorem nat_off_le {a b c x : Nat} (h : a + b ≤ c) : x + a + b ≤ x + c :=
  Nat.add_assoc x a b ▸ Nat.add_le_add_left h x
private theorem nat_mod4_cases (k : Nat) (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  match k with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 4 _))
private theorem u32_ofBytes4_nat {b0 b1 b2 b3 : UInt8} :
    (((((0 : Int) * 256 + (b3.toNat : Int)) * 256 + (b2.toNat : Int)) * 256 +
      (b1.toNat : Int)) * 256 + (b0.toNat : Int)) =
    ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) := by
  rw [Int.zero_mul, Int.zero_add]; simp only [Int.natCast_add, Int.natCast_mul]
  change (((b3.toNat : Int) * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat =
    b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
  rw [Int.add_comm (b0.toNat : Int), Int.mul_comm (256 : Int),
      Int.add_comm (b1.toNat : Int), Int.mul_comm (256 : Int),
      Int.add_comm (b2.toNat : Int), Int.mul_comm (256 : Int)]
private theorem u32_bytes4_extract {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    let v := b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
    v % 256 = b0 ∧ (v / 256) % 256 = b1 ∧ (v / 65536) % 256 = b2 ∧ (v / 16777216) % 256 = b3 := by
  dsimp only; have hpos : 0 < 256 := by decide
  have d1 : (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256 = b1 + 256 * (b2 + 256 * b3) := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, Nat.zero_add]
  have d2 : (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 65536 = b2 + 256 * b3 := by
    rw [show (65536 : Nat) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul, d1,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1, Nat.zero_add]
  have d3 : (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 16777216 = b3 := by
    rw [show (16777216 : Nat) = 65536 * 256 from rfl, ← Nat.div_div_eq_div_mul, d2,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h2, Nat.zero_add]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0],
    by rw [d1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1],
    by rw [d2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2], by rw [d3, Nat.mod_eq_of_lt h3]⟩
private theorem u32_nat_recomp (n : Nat) (hlt : n < 2 ^ 32) :
    n % 256 + 256 * ((n / 256) % 256 + 256 * ((n / 65536) % 256 + 256 * ((n / 16777216) % 256))) =
      n := by
  have h2 : n / 65536 = (n / 65536) % 256 + 256 * (n / 16777216) := by
    rw [show (16777216 : Nat) = 65536 * 256 from rfl, ← Nat.div_div_eq_div_mul,
        Nat.add_comm, Nat.div_add_mod]
  have h1 : n / 256 = (n / 256) % 256 + 256 * (n / 65536) := by
    rw [show (65536 : Nat) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul,
        Nat.add_comm, Nat.div_add_mod]
  have h3 : n / 16777216 < 256 := Nat.div_lt_of_lt_mul hlt
  rw [Nat.mod_eq_of_lt h3, ← h2, ← h1, Nat.add_comm, Nat.div_add_mod]
private theorem bv32_sub_sram_setup {spVal : BitVec 32} {k : Nat}
    (hLo : SRAM_BASE.toNat + k ≤ spVal.toNat) (hHi : spVal.toNat ≤ SRAM_TOP.toNat)
    (hSpAl : spVal.toNat % 4 = 0) (hk4 : k % 4 = 0) :
    let spB := spVal - BitVec.ofNat 32 k
    spB.toNat = spVal.toNat - k ∧ spVal = spB + BitVec.ofNat 32 k ∧
    InSramSpan spB k ∧ spB.toNat + k < 2 ^ 32 ∧ spB.toNat % 4 = 0 ∧
    spB.toNat + k ≤ spVal.toNat := by
  have hkLe : k ≤ spVal.toNat := Nat.le_trans (Nat.le_add_left k _) hLo
  have hkLt : k < 2 ^ 32 := Nat.lt_of_le_of_lt hkLe spVal.isLt
  have hSub : (spVal - BitVec.ofNat 32 k).toNat = spVal.toNat - k := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]; exact hkLe)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]
  have hSpan : InSramSpan (spVal - BitVec.ofNat 32 k) k :=
    ⟨by rw [hSub]; exact Nat.le_sub_of_add_le hLo,
     by rw [hSub, Nat.sub_add_cancel hkLe]; exact hHi⟩
  have hAl : (spVal - BitVec.ofNat 32 k).toNat % 4 = 0 := by
    rw [hSub]; have h2 : (spVal.toNat - k + k) % 4 = 0 := (Nat.sub_add_cancel hkLe).symm ▸ hSpAl
    rw [Nat.add_mod, hk4, Nat.add_zero, Nat.mod_mod] at h2; exact h2
  exact ⟨hSub, (BitVec.sub_add_cancel spVal _).symm, hSpan, nat_lt_pow32_of_sram hSpan, hAl,
    by rw [hSub, Nat.sub_add_cancel hkLe]; exact Nat.le_refl _⟩
private theorem bv32_add_sram_off {spVal : BitVec 32} {off : Nat}
    (hHi : spVal.toNat ≤ SRAM_TOP.toNat) (hoff : SRAM_TOP.toNat + off < 2 ^ 32) :
    (spVal + BitVec.ofNat 32 off).toNat = spVal.toNat + off :=
  bv32_add_ofNat_toNat_ow (Nat.lt_of_le_of_lt (Nat.add_le_add_right hHi off) hoff)
private theorem bv32_add_mod4 {a b : BitVec 32} {k : Nat} (ha : a.toNat % 4 = 0)
    (hk : k % 4 = 0) (hTo : b.toNat = a.toNat + k) : b.toNat % 4 = 0 := by
  rw [hTo, Nat.add_mod, ha, hk]
private theorem sram_off_nw {a spVal : BitVec 32} {off len : Nat}
    (hTo : a.toNat = spVal.toNat + off) (hHi : spVal.toNat ≤ SRAM_TOP.toNat)
    (hBnd : SRAM_TOP.toNat + off + len < 2 ^ 32) : a.toNat + len < 2 ^ 32 := by
  rw [hTo]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hHi off) len) hBnd

public theorem disjointSpan_sub_ge {a1 a2 : BitVec 32} {n1 n2 : Nat}
    (h1 : a1.toNat + n1 ≤ 2 ^ 32) (h2 : a2.toNat + n2 ≤ 2 ^ 32)
    (hDisj : DisjointSpan a1 n1 a2 n2) {i : Nat} (hi : i < n2) :
    n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat := by
  by_cases hGe : n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat
  · exact hGe
  · exfalso
    have hIn := (bv32_in_span_iff h1).mp (Nat.lt_of_not_ge hGe)
    have hi32 : i < 2 ^ 32 := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_left n2 _) h2)
    have hSum : a2.toNat + i < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) h2
    have hAdd : (a2 + BitVec.ofNat 32 i).toNat = a2.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32, Nat.mod_eq_of_lt hSum]
    rw [hAdd] at hIn
    rcases hDisj with hL | hR
    · exact Nat.not_lt.mpr (Nat.le_trans hL (Nat.le_add_right _ i)) hIn.2
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi a2.toNat)
        (Nat.le_trans hR hIn.1))

private theorem disj_sp_le {a1 a2 : BitVec 32} {n1 n2 : Nat}
    (h1 : a1.toNat + n1 ≤ 2 ^ 32) (h2 : a2.toNat + n2 ≤ 2 ^ 32)
    (hle : a1.toNat + n1 ≤ a2.toNat) {i : Nat} (hi : i < n2) :
    n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat := disjointSpan_sub_ge h1 h2 (Or.inl hle) hi
private theorem disj_sp_ge {a1 a2 : BitVec 32} {n1 n2 : Nat}
    (h1 : a1.toNat + n1 ≤ 2 ^ 32) (h2 : a2.toNat + n2 ≤ 2 ^ 32)
    (hle : a2.toNat + n2 ≤ a1.toNat) {i : Nat} (hi : i < n2) :
    n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat := disjointSpan_sub_ge h1 h2 (Or.inr hle) hi
private theorem disj_rom_sram {a1 : BitVec 32} {n1 off len : Nat}
    (hLo : SRAM_BASE.toNat ≤ a1.toNat) (h1 : a1.toNat + n1 ≤ 2 ^ 32)
    (hFit : off + len ≤ bao1xBoot0Size) {i : Nat} (hi : i < len) :
    n1 ≤ (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i - a1).toNat := by
  have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hOff : (BOOT0_START + BitVec.ofNat 32 off).toNat = 0x6000_0000 + off :=
    bv32_add_ofNat_toNat_ow (by rw [hB]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.le_trans (Nat.le_add_right off len) hFit) _) (by decide))
  have hEnd : (BOOT0_START + BitVec.ofNat 32 off).toNat + len ≤ SRAM_BASE.toNat := by
    rw [hOff, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hFit _) (by decide)
  exact disj_sp_ge h1 (Nat.le_trans hEnd (by decide)) (Nat.le_trans hEnd hLo) hi

public theorem extHashMap_not_mem_of_get?_none {m : Mem 32} {k : BitVec 32}
    (h : m.get? k = none) : k ∉ m := by
  intro hm
  rw [Std.ExtHashMap.get?_eq_getElem?] at h
  have hS : m[k]?.isSome = true := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm
  rw [h] at hS; cases hS

public theorem foldl_erase_get? (base : BitVec 32) :
    ∀ (n : Nat) (m : Mem 32), n ≤ 2 ^ 32 → ∀ (k : BitVec 32),
      ((List.range n).foldl (fun acc i => acc.erase (base + BitVec.ofNat 32 i)) m).get? k =
        if n ≤ (k - base).toNat then m.get? k else none
  | 0, m, _, k => by simp
  | n + 1, m, hLen, k => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase,
        ← Std.ExtHashMap.get?_eq_getElem?,
        foldl_erase_get? base n m (Nat.le_trans (Nat.le_succ n) hLen) k]
    by_cases hEq : base + BitVec.ofNat 32 n = k
    · subst hEq
      have hSub : (base + BitVec.ofNat 32 n - base).toNat = n := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_succ_le hLen)]
      simp only [beq_self_eq_true, ↓reduceIte, hSub]
      exact (ite_eq_right (Nat.not_le.mpr (Nat.lt_succ_self n))).symm
    · have hNe : (base + BitVec.ofNat 32 n == k) = false := beq_false_of_ne hEq
      have hSubNe : (k - base).toNat ≠ n := fun hS => by
        have h1 : BitVec.ofNat 32 (k - base).toNat = k - base :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt)
        apply hEq; rw [← hS, h1, BitVec.add_comm, BitVec.sub_add_cancel]
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      by_cases hLt : n ≤ (k - base).toNat
      · rw [ite_eq_left hLt, ite_eq_left (nat_succ_le_of_lt_ne hLt hSubNe)]
      · rw [ite_eq_right hLt, ite_eq_right (nat_not_succ_le_of_not_le hLt)]

private theorem mem_carve_at (dmem : Mem 32) (base : BitVec 32) (bs : List UInt8)
    (hLen : bs.length ≤ 2 ^ 32)
    (hGet : ∀ i (hi : i < bs.length), dmem.get? (base + BitVec.ofNat 32 i) = some bs[i]) :
    ∃ rest : Mem 32,
      (Eq (bs.At base) ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, bs.length ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < bs.length → rest.get? k = none) := by
  let rest : Mem 32 :=
    (List.range bs.length).foldl (fun acc i => acc.erase (base + BitVec.ofNat 32 i)) dmem
  have hRestGet : ∀ k : BitVec 32,
      rest.get? k = if bs.length ≤ (k - base).toNat then dmem.get? k else none :=
    foldl_erase_get? base bs.length dmem hLen
  have hUnion : (bs.At base).union rest = dmem := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        get?_At bs base k hLen, ← Std.ExtHashMap.get?_eq_getElem?,
        ← Std.ExtHashMap.get?_eq_getElem?, hRestGet k]
    by_cases hLt : (k - base).toNat < bs.length
    · rw [List.getElem?_eq_getElem hLt, ite_eq_right (Nat.not_le.mpr hLt), Option.none_or]
      have hSelf : base + BitVec.ofNat 32 (k - base).toNat = k := by
        have hEq : BitVec.ofNat 32 (k - base).toNat = k - base :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt)
        rw [hEq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hG := hGet (k - base).toNat hLt
      rw [hSelf] at hG; exact hG.symm
    · have hGe : bs.length ≤ (k - base).toNat := Nat.le_of_not_lt hLt
      rw [List.getElem?_eq_none hGe, ite_eq_left hGe, Option.or_none]
  have hInter : (bs.At base).inter rest = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    by_cases hLt : (k - base).toNat < bs.length
    · exact extHashMap_not_mem_of_get?_none
        (by rw [hRestGet k, ite_eq_right (Nat.not_le.mpr hLt)]) hk.2
    · exact extHashMap_not_mem_of_get?_none
        (by rw [Std.ExtHashMap.get?_eq_getElem?, get?_At bs base k hLen,
                List.getElem?_eq_none (Nat.le_of_not_lt hLt)]) hk.1
  refine ⟨rest, ?_, fun k hk => by rw [hRestGet k, ite_eq_left hk],
    fun k hk => by rw [hRestGet k, ite_eq_right (Nat.not_le.mpr hk)]⟩
  rw [LeanQbe.T.sep_iff]
  exact ⟨bs.At base, rest, hUnion, hInter, rfl, rfl⟩

private theorem mem_carve_sram_words_from (dmem0 dmem : Mem 32) (base : BitVec 32) (nWords : Nat)
    (hSram : SramMapped dmem0) (hSpan : InSramSpan base (4 * nWords))
    (hAgree : ∀ i < 4 * nWords, dmem.get? (base + BitVec.ofNat 32 i) =
      dmem0.get? (base + BitVec.ofNat 32 i)) :
    ∃ (w : Nat → BitVec 32) (rest : Mem 32),
      ((CryptoRegionV2.word base nWords w).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, 4 * nWords ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < 4 * nWords → rest.get? k = none) := by
  have hNW : base.toNat + 4 * nWords < 2 ^ 32 := nat_lt_pow32_of_sram hSpan
  have hEx : ∀ i < 4 * nWords, ∃ b : UInt8, dmem.get? (base + BitVec.ofNat 32 i) = some b := by
    intro i hi; rw [hAgree i hi]
    have hAdd : (base + BitVec.ofNat 32 i).toNat = base.toNat + i :=
      bv32_add_ofNat_toNat_ow (Nat.lt_trans (Nat.add_lt_add_left hi _) hNW)
    exact hSram _ (hAdd.symm ▸ Nat.le_trans hSpan.1 (Nat.le_add_right _ i))
      (hAdd.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hSpan.2)
  let bFn : Nat → UInt8 := fun i =>
    if hi : i < 4 * nWords then Classical.choose (hEx i hi) else 0
  let bs : List UInt8 := (List.range (4 * nWords)).map bFn
  have hLen : bs.length = 4 * nWords := by simp [bs]
  have hGet : ∀ i (hi : i < bs.length), dmem.get? (base + BitVec.ofNat 32 i) = some bs[i] := by
    intro i hi; have hi' : i < 4 * nWords := hLen ▸ hi
    simp only [bs, List.getElem_map, List.getElem_range, bFn, hi', ↓reduceDIte]
    exact Classical.choose_spec (hEx i hi')
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_at dmem base bs
    (hLen.symm ▸ Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNW)) hGet
  let w : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt bs (4 * j)
  rw [← wordRegionV2_bytesU32LEAt base nWords bs hLen] at hSep
  exact ⟨w, rest, hSep, fun k hk => hOut k (hLen.symm ▸ hk), fun k hk => hIn k (hLen.symm ▸ hk)⟩

private theorem mem_loadInt1_get? {dmem : Mem 32} {a : BitVec 32} {b : UInt8}
    (h : Mem.loadInt dmem a 1 = some (b.toNat : Int)) :
    dmem.get? a = some b := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
    id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h
  cases hG : dmem.get? a with
  | none => rw [hG] at h; cases h
  | some b' =>
    rw [hG] at h
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, Int.ofBytes,
      List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add] at h
    exact congrArg some (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Int.ofNat.inj h)))

private theorem mem_loadU32_get? {dmem : Mem 32} {a v : BitVec 32}
    (h : memLoadU32 dmem a v) :
    ∀ j < 4, dmem.get? (a + BitVec.ofNat 32 j) =
      some (UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8)) := by
  unfold memLoadU32 at h
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  change (([0, 1, 2, 3].map fun j => dmem.get? (a + BitVec.ofNat 32 j)).mapM id).map
    Int.ofBytes = some (v.toNat : Int) at h
  simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
    Option.pure_def, Option.bind_eq_bind] at h
  cases h0 : dmem.get? (a + BitVec.ofNat 32 0) with
  | none => rw [h0] at h; cases h
  | some b0 =>
    cases h1 : dmem.get? (a + BitVec.ofNat 32 1) with
    | none => rw [h0, h1] at h; cases h
    | some b1 =>
      cases h2 : dmem.get? (a + BitVec.ofNat 32 2) with
      | none => rw [h0, h1, h2] at h; cases h
      | some b2 =>
        cases h3 : dmem.get? (a + BitVec.ofNat 32 3) with
        | none => rw [h0, h1, h2, h3] at h; cases h
        | some b3 =>
          rw [h0, h1, h2, h3] at h
          simp only [Option.bind_some, Option.map_some, Option.some.injEq,
            Int.ofBytes, List.foldr_cons, List.foldr_nil] at h
          rw [u32_ofBytes4_nat] at h
          have hSum : v.toNat =
              b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) :=
            (Int.ofNat.inj h).symm
          obtain ⟨he0, he1, he2, he3⟩ := u32_bytes4_extract
            b0.toBitVec.isLt b1.toBitVec.isLt b2.toBitVec.isLt b3.toBitVec.isLt
          have hMk : ∀ {x : UInt8} {k : Nat} (hk : ((v >>> k).setWidth 8).toNat = x.toNat),
              some x = some (UInt8.ofBitVec ((v >>> k).setWidth 8)) := fun hk =>
            congrArg some (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hk.symm))
          have hSh : ∀ k, ((v >>> k).setWidth 8).toNat = (v.toNat / 2 ^ k) % 256 := fun k => by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          intro j hj; rcases nat_mod4_cases j hj with rfl | rfl | rfl | rfl
          · rw [h0]; exact hMk (by
              rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, hSum]; exact he0)
          · rw [h1]; exact hMk (by rw [hSh, hSum]; exact he1)
          · rw [h2]; exact hMk (by rw [hSh, hSum]; exact he2)
          · rw [h3]; exact hMk (by rw [hSh, hSum]; exact he3)

private theorem mem_carve_rodata (dmem0 dmem : Mem 32) (off len : Nat)
    (hLayout : Bao1xMmioMemLayout dmem0) (hFit : off + len ≤ bao1xBoot0Size)
    (hAgree : ∀ i < len, dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
      dmem0.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.rodata off len).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, len ≤ (k - (BOOT0_START + BitVec.ofNat 32 off)).toNat →
        rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - (BOOT0_START + BitVec.ofNat 32 off)).toNat < len →
        rest.get? k = none) := by
  let bs : List UInt8 := (List.range len).map (fun i => boot0ByteAt (off + i))
  have hLen : bs.length = len := by simp [bs]
  have hGet : ∀ i (hi : i < bs.length),
      dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) = some bs[i] := by
    intro i hi; have hi' : i < len := hLen ▸ hi
    rw [hAgree i hi', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hL := mem_loadInt1_get?
      (hLayout.2.1 (off + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi' off) hFit))
    simpa [bs, List.getElem_map, List.getElem_range] using hL
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_at dmem (BOOT0_START + BitVec.ofNat 32 off)
    bs (hLen.symm ▸ Nat.le_trans (Nat.le_trans (Nat.le_add_left len off) hFit) (by decide)) hGet
  have hRo : (CryptoRegionV2.rodata off len).asSep =
      Eq (bs.At (BOOT0_START + BitVec.ofNat 32 off)) := rfl
  rw [← hRo] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (hLen.symm ▸ hk), fun k hk => hIn k (hLen.symm ▸ hk)⟩

private theorem mem_carve_byte_from (dmem : Mem 32) (base : BitVec 32) (n : Nat)
    (f : Nat → UInt8) (hLen : n ≤ 2 ^ 32)
    (hGet : ∀ i < n, dmem.get? (base + BitVec.ofNat 32 i) = some (f i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.byte base n f).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, n ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < n → rest.get? k = none) := by
  let bs : List UInt8 := (List.range n).map f
  have hBLen : bs.length = n := by simp [bs]
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_at dmem base bs (hBLen.symm ▸ hLen) (fun i hi => by
    have hi' : i < n := hBLen ▸ hi
    simpa [bs, List.getElem_map, List.getElem_range] using hGet i hi')
  have hB : (CryptoRegionV2.byte base n f).asSep = Eq (bs.At base) := rfl
  rw [← hB] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (hBLen.symm ▸ hk), fun k hk => hIn k (hBLen.symm ▸ hk)⟩

private theorem mem_carve_word_from (dmem : Mem 32) (base : BitVec 32) (nWords : Nat)
    (w : Nat → BitVec 32) (hLen : 4 * nWords ≤ 2 ^ 32)
    (hGet : ∀ i < nWords, memLoadU32 dmem (base + BitVec.ofNat 32 (4 * i)) (w i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.word base nWords w).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, 4 * nWords ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < 4 * nWords → rest.get? k = none) := by
  let f : Nat → UInt8 := fun idx =>
    UInt8.ofBitVec ((w (idx / 4) >>> (8 * (idx % 4))).setWidth 8)
  have hGetB : ∀ idx < 4 * nWords, dmem.get? (base + BitVec.ofNat 32 idx) = some (f idx) := by
    intro idx hIdx
    have hW := mem_loadU32_get? (hGet (idx / 4) (Nat.div_lt_of_lt_mul hIdx)) (idx % 4)
      (Nat.mod_lt idx (by decide))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hW
    exact hW
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_byte_from dmem base (4 * nWords) f hLen hGetB
  have hEqW : (CryptoRegionV2.byte base (4 * nWords) f).asSep =
      (CryptoRegionV2.word base nWords w).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 base nWords w]
    exact byteRegionV2_congr base (4 * nWords) f (wordBytes w) (fun idx _ => by
      dsimp only [f, wordBytes]; rw [int_toBytes4_eq_u32]
      rcases nat_mod4_cases (idx % 4) (Nat.mod_lt idx (by decide)) with h | h | h | h <;> simp [h])
  rw [hEqW] at hSep
  exact ⟨rest, hSep, hOut, hIn⟩

private theorem sep_unfold_union {a b d : Mem 32} (h : (Eq a ⋆ Eq b) d) :
    d = a.union b ∧ a.inter b = ∅ := by
  rw [LeanQbe.T.sep_iff] at h; rcases h with ⟨a', b', hu, hi, rfl, rfl⟩; exact ⟨hu.symm, hi⟩
private theorem sram_disjoint_boot0_rom {spCal : BitVec 32} {n : Nat} (hSpan : InSramSpan spCal n) :
    DisjointSpan spCal n BOOT0_START bao1xBoot0Size :=
  Or.inr (Nat.le_trans (by decide : BOOT0_START.toNat + bao1xBoot0Size ≤ SRAM_BASE.toNat) hSpan.1)

public theorem loadInt_eq_of_get?_eq {m1 m2 : Mem 32} {a : BitVec 32} {n : Nat}
    (h : ∀ i < n, m1.get? (a + BitVec.ofNat 32 i) = m2.get? (a + BitVec.ofNat 32 i)) :
    Mem.loadInt m1 a n = Mem.loadInt m2 a n := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 2; apply List.map_congr_left; intro i hi; exact h i (List.mem_range.mp hi)

private theorem sram_sep_get?_out {dmem0 d : Mem 32} {spCal : BitVec 32} {totalWords : Nat}
    {w : Nat → BitVec 32} {F : Mem 32 → Prop}
    (hSpan : InSramSpan spCal (4 * totalWords))
    (hUnique : ∀ m, F m → ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      m.get? k = dmem0.get? k)
    (hSep : ((CryptoRegionV2.word spCal totalWords w).asSep ⋆ F) d)
    {k : BitVec 32} (hk : 4 * totalWords ≤ (k - spCal).toNat) :
    d.get? k = dmem0.get? k := by
  rw [LeanQbe.T.sep_iff] at hSep; rcases hSep with ⟨a, b, hu, _, ha, hb⟩
  have hNW := nat_le_pow32_of_sram hSpan
  let bs := (CryptoRegionV2.word spCal totalWords w).toBytes
  have hBsLen : bs.length = 4 * totalWords := word_toBytes_len_v2 spCal totalWords w
  have ha' : a = bs.At spCal := ha.symm
  rw [← hu, ha', Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union,
      get?_At bs spCal k (hBsLen.symm ▸ Nat.le_trans (Nat.le_add_left _ _) hNW),
      ← Std.ExtHashMap.get?_eq_getElem?, List.getElem?_eq_none (hBsLen.symm ▸ hk), Option.or_none]
  exact hUnique b hb k hk

private theorem layoutPreservingFrame_of_sep_eq {dmem0 : Mem 32} {spCal : BitVec 32}
    {totalWords : Nat} {F : Mem 32 → Prop}
    (hLay0 : Bao1xMmioMemLayout dmem0) (hSpan : InSramSpan spCal (4 * totalWords))
    (hUnique : ∀ m, F m → ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      m.get? k = dmem0.get? k) : LayoutPreservingFrame spCal totalWords F := by
  intro w d hSep
  have hNW := nat_le_pow32_of_sram hSpan
  have hGetOut := fun k hk => sram_sep_get?_out hSpan hUnique hSep (k := k) hk
  have hRomEq : ∀ off k, off + k ≤ bao1xBoot0Size →
      Mem.loadInt d (BOOT0_START + BitVec.ofNat 32 off) k =
      Mem.loadInt dmem0 (BOOT0_START + BitVec.ofNat 32 off) k := fun off k hFit =>
    loadInt_eq_of_get?_eq fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hGetOut _ (disjointSpan_sub_ge hNW (by decide)
        (sram_disjoint_boot0_rom hSpan) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hFit))
  refine ⟨?_, fun off h => (hRomEq off 1 (Nat.succ_le_of_lt h)).trans (hLay0.2.1 off h),
    fun off h => (hRomEq off 2 h).trans (hLay0.2.2.1 off h),
    fun off h => (hRomEq off 4 h).trans (hLay0.2.2.2 off h)⟩
  intro addr hAp wBytes hw
  have hBase : 4 * totalWords ≤ (addr - spCal).toNat := by
    by_cases hGe : 4 * totalWords ≤ (addr - spCal).toNat
    · exact hGe
    · exfalso; have hIn := (bv32_in_span_iff hNW).mp (Nat.lt_of_not_ge hGe)
      exact sram_disjoint_m0_m1 (Nat.le_trans hSpan.1 hIn.1)
        (Nat.lt_of_lt_of_le hIn.2 hSpan.2) hAp
  have hNone0 : dmem0.get? addr = none := by
    have hL1 := hLay0.1 addr hAp 1 (by decide)
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hL1
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hL1
    cases hG : dmem0.get? addr with
    | none => rfl | some _ => rw [hG] at hL1; simp at hL1
  have hNone : d.get? addr = none := (hGetOut addr hBase).trans hNone0
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases wBytes with
  | zero => exact absurd hw (Nat.not_lt_zero _)
  | succ m =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, BitVec.add_zero, List.mapM_cons, id_eq, hNone, Option.bind_eq_bind]
    rfl

private theorem msgPreservingFrame_of_sep_eq {dmem0 : Mem 32} {spCal msgPtr : BitVec 32}
    {totalWords : Nat} {msg : List UInt8} {F : Mem 32 → Prop}
    (hMsg0 : MemReadsBytes dmem0 msgPtr msg) (hSpan : InSramSpan spCal (4 * totalWords))
    (hMsgNW : msgPtr.toNat + msg.length ≤ 2 ^ 32)
    (hDisj : DisjointSpan spCal (4 * totalWords) msgPtr msg.length)
    (hUnique : ∀ m, F m → ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      m.get? k = dmem0.get? k) : MsgPreservingFrame spCal totalWords msgPtr msg F := by
  intro w d hSep i hi
  rw [loadInt_eq_of_get?_eq (m1 := d) (m2 := dmem0) fun j hj => by
    have hJ0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst hJ0; rw [BitVec.add_zero]
    exact sram_sep_get?_out hSpan hUnique hSep
      (disjointSpan_sub_ge (nat_le_pow32_of_sram hSpan) hMsgNW hDisj hi)]
  exact hMsg0 i hi

private theorem sep_det_pair {A B : Mem 32 → Prop}
    (hA : ∀ x y, A x → A y → x = y) (hB : ∀ x y, B x → B y → x = y) :
    ∀ x y, (A ⋆ B) x → (A ⋆ B) y → x = y := by
  intro x y hx hy; rw [LeanQbe.T.sep_iff] at hx hy
  rcases hx with ⟨x1, x2, hux, _, hAx, hBx⟩; rcases hy with ⟨y1, y2, huy, _, hAy, hBy⟩
  rw [← hux, ← huy, hA x1 y1 hAx hAy, hB x2 y2 hBx hBy]
private theorem sep_det_eq (a : Mem 32) : ∀ x y, Eq a x → Eq a y → x = y :=
  fun _ _ hx hy => hx.symm.trans hy

/-! ## 2. `MemHasExtPoint160`, `MemHasVerifyingKey`, & Projective-Equivalence Bridges -/

private theorem memLoadU32_of_wordRegionV2 {dmem : Mem 32} {base : BitVec 32} {nWords : Nat}
    {w : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hFit : 4 * nWords ≤ 2 ^ 32)
    (hMem : ((CryptoRegionV2.word base nWords w).asSep ⋆ frame) dmem)
    (i : Nat) (hi : i < nWords) :
    memLoadU32 dmem (base + BitVec.ofNat 32 (4 * i)) (w i) := by
  have hiLe : i ≤ nWords := Nat.le_of_lt hi
  have hsum1 : i + (nWords - i) = nWords := Nat.add_sub_cancel' hiLe
  have hSp1 := wordRegionV2_split_at base i (nWords - i) w (hsum1.symm ▸ hFit)
  rw [hsum1] at hSp1
  have h1le : 1 ≤ nWords - i := Nat.sub_pos_of_lt hi
  have hsum2 : 1 + (nWords - i - 1) = nWords - i := Nat.add_sub_cancel' h1le
  have hSp2 := wordRegionV2_split_at (base + BitVec.ofNat 32 (4 * i)) 1 (nWords - i - 1)
    (fun j => w (i + j))
    (Nat.le_trans (Nat.mul_le_mul_left 4 (hsum2.symm ▸ Nat.sub_le nWords i)) hFit)
  rw [hsum2] at hSp2
  rw [hSp1, hSp2] at hMem
  have hOne : (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * i)) 1 (fun j => w (i + j))).asSep =
      Eq ((Int.toBytes 4 (w i).toInt).At (base + BitVec.ofNat 32 (4 * i))) := by
    unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; simp
  rw [hOne] at hMem
  have hL := Mem.loadInt_sep (Int.toBytes 4 (w i).toInt)
    (base + BitVec.ofNat 32 (4 * i)) 4
    ((CryptoRegionV2.word base i w).asSep ⋆
     (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 (4 * 1))
       (nWords - i - 1) (fun j => w (i + (1 + j)))).asSep ⋆ frame)
    dmem (chSep hMem) (Int.toBytes_length 4 _) (by decide)
  unfold memLoadU32; rw [hL]
  have hB : Int.ofBytes (Int.toBytes 4 (w i).toInt) = ((w i).toNat : Int) := by
    rw [int_toBytes4_eq_u32]
    simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil]
    rw [u32_ofBytes4_nat]
    have hb : ∀ k, (UInt8.ofBitVec ((w i >>> k).setWidth 8)).toNat = ((w i).toNat / 2 ^ k) % 256 :=
      fun k => by
        change ((w i >>> k).setWidth 8).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h0 := hb 0; have h8 := hb 8; have h16 := hb 16; have h24 := hb 24
    simp only [Nat.pow_zero, Nat.div_one, BitVec.ushiftRight_zero] at h0
    rw [h0, h8, h16, h24]
    exact congrArg Int.ofNat (u32_nat_recomp (w i).toNat (w i).isLt)
  exact congrArg some hB

/-- Bridge from `ExtPointRegion` (`Boot0Ed25519CurveBase`) with `< 2 ^ 26` limbs to
`MemHasExtPoint160` (`Boot0Ed25519Spec`). -/
private theorem memHasExtPoint160_of_extPointRegion {dmem : Mem 32} {ptr : BitVec 32}
    {xW yW zW tW : Nat → BitVec 32} {frame : Mem 32 → Prop} {P A : ExtPoint}
    (hMem : (ExtPointRegion ptr xW yW zW tW ⋆ frame) dmem)
    (hPValid : P.Valid) (hPEq : P.Equiv A)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hX : feVal xW % p25519 = P.X % p25519) (hY : feVal yW % p25519 = P.Y % p25519)
    (hZ : feVal zW % p25519 = P.Z % p25519) (hT : feVal tW % p25519 = P.T % p25519) :
    MemHasExtPoint160 dmem ptr A := by
  unfold ExtPointRegion at hMem
  have hMk : ∀ (p : BitVec 32) (w : Nat → BitVec 32) (R : Mem 32 → Prop) (v : Nat),
      ((CryptoRegionV2.word p 10 w).asSep ⋆ R) dmem → Fe2625Bnd (2 ^ 26) w →
      feVal w % p25519 = v % p25519 →
      ∃ limbs : Fin 10 → BitVec 32,
        (∀ i : Fin 10, memLoadU32 dmem (p + BitVec.ofNat 32 (4 * i.val)) (limbs i)) ∧
        (∀ i : Fin 10, (limbs i).toNat < 2 ^ 26) ∧
        feVal (fun i => if hi : i < 10 then limbs ⟨i, hi⟩ else 0#32) % p25519 = v % p25519 :=
    fun p w R _ hm hb hv =>
      ⟨fun i => w i.val, fun i => memLoadU32_of_wordRegionV2 (by decide) hm i.val i.isLt,
        fun i => hb i.val i.isLt, hv⟩
  exact ⟨P, hPValid.1, hPValid.2, hPEq,
    hMk ptr xW _ P.X (chSep hMem) hBX hX, hMk (ptr + 40#32) yW _ P.Y (chSep hMem) hBY hY,
    hMk (ptr + 80#32) zW _ P.Z (chSep hMem) hBZ hZ,
    hMk (ptr + 120#32) tW _ P.T (chSep hMem) hBT hT⟩

private theorem natToLEBytes_getElem_aux :
    ∀ (len n j : Nat) (hj : j < len),
      (natToLEBytes len n)[j]'(by rw [natToLEBytes_length]; exact hj) =
        UInt8.ofNat ((n / 2 ^ (8 * j)) % 256)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, n, 0, _ => by simp [natToLEBytes]
  | m + 1, n, k + 1, hj => by
    simp only [natToLEBytes, List.getElem_cons_succ]
    rw [natToLEBytes_getElem_aux m (n / 256) k (Nat.lt_of_succ_lt_succ hj), Nat.div_div_eq_div_mul,
        show 256 * 2 ^ (8 * k) = 2 ^ (8 * (k + 1)) by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]]

private theorem bvToLEBytes_eq_map (w n : Nat) (x : BitVec w) :
    natToLEBytes n x.toNat =
      (List.range n).map (fun i => UInt8.ofBitVec (x.extractLsb' (8 * i) 8)) := by
  apply List.ext_getElem (by rw [natToLEBytes_length, List.length_map, List.length_range])
  intro i h1 h2
  have hi : i < n := by simpa [List.length_map, List.length_range] using h2
  simp only [List.getElem_map, List.getElem_range]
  rw [natToLEBytes_getElem_aux n x.toNat i hi]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((x.toNat / 2 ^ (8 * i)) % 256) % 256 = (x.extractLsb' (8 * i) 8).toNat
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_mod]

private theorem bv256ToLEBytes_eq_map (pk : BitVec 256) :
    bv256ToLEBytes pk = (List.range 32).map (fun i => UInt8.ofBitVec (pk.extractLsb' (8 * i) 8)) :=
  bvToLEBytes_eq_map 256 32 pk

private theorem bv512ToLEBytes_eq_map (sig : BitVec 512) :
    bv512ToLEBytes sig =
      (List.range 64).map (fun i => UInt8.ofBitVec (sig.extractLsb' (8 * i) 8)) :=
  bvToLEBytes_eq_map 512 64 sig

private theorem memHasVerifyingKey_of_agree {m1 m2 : Mem 32} {vkPtr : BitVec 32} {pk : BitVec 256}
    (hAg : ∀ i < 192, m2.get? (vkPtr + BitVec.ofNat 32 i) = m1.get? (vkPtr + BitVec.ofNat 32 i))
    (hVk : MemHasVerifyingKey m1 vkPtr pk) :
    MemHasVerifyingKey m2 vkPtr pk := by
  rcases hVk with ⟨hPk, A, hDecA, P, hOnC, hZNe, hEqA,
    ⟨lx, hlx, hbx, hvx⟩, ⟨ly, hly, hby, hvy⟩, ⟨lz, hlz, hbz, hvz⟩, ⟨lt, hlt, hbt, hvt⟩⟩
  have hU : ∀ off, off + 4 ≤ 192 → ∀ w,
      memLoadU32 m1 (vkPtr + BitVec.ofNat 32 off) w →
      memLoadU32 m2 (vkPtr + BitVec.ofNat 32 off) w := fun off ho w hl => by
    unfold memLoadU32 at hl ⊢
    rw [loadInt_eq_of_get?_eq (m1 := m2) (m2 := m1) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hAg (off + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) ho)]
    exact hl
  have hFe : ∀ (off : BitVec 32) (baseOff : Nat) (limbs : Fin 10 → BitVec 32),
      vkPtr + BitVec.ofNat 32 baseOff = vkPtr + 32#32 + off → baseOff + 40 ≤ 192 →
      (∀ i : Fin 10, memLoadU32 m1 (vkPtr + 32#32 + off + BitVec.ofNat 32 (4 * i.val)) (limbs i)) →
      (∀ i : Fin 10, memLoadU32 m2 (vkPtr + 32#32 + off + BitVec.ofNat 32 (4 * i.val)) (limbs i)) :=
    fun off baseOff limbs hEq hFit hL i => by
      have h4 : baseOff + 4 * i.val + 4 ≤ 192 :=
        Nat.add_assoc baseOff (4 * i.val) 4 ▸
          Nat.le_trans (Nat.add_le_add_left (nat_mul4_le_of_lt i.isLt) baseOff) hFit
      have h := hU (baseOff + 4 * i.val) h4 (limbs i) (by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hEq]; exact hL i)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hEq] at h
  refine ⟨fun i hi => by
    unfold memLoadU8; rw [loadInt_eq_of_get?_eq (m1 := m2) (m2 := m1) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hAg (i + j) (Nat.lt_trans (Nat.add_lt_add_left hj i)
        (Nat.lt_trans (Nat.add_lt_add_right hi 1) (by decide)))]
    exact hPk i hi, A, hDecA, P, hOnC, hZNe, hEqA,
    ⟨lx, hFe 0#32 32 lx (by rw [BitVec.add_zero]) (by decide)
      (fun i => by rw [BitVec.add_zero]; exact hlx i) |> fun h i => by
        have := h i; rwa [BitVec.add_zero] at this, hbx, hvx⟩,
    ⟨ly, hFe 40#32 72 ly (by rw [BitVec.add_assoc]; rfl) (by decide) hly, hby, hvy⟩,
    ⟨lz, hFe 80#32 112 lz (by rw [BitVec.add_assoc]; rfl) (by decide) hlz, hbz, hvz⟩,
    ⟨lt, hFe 120#32 152 lt (by rw [BitVec.add_assoc]; rfl) (by decide) hlt, hbt, hvt⟩⟩

private theorem carve_sep_chain2 {m m1 m2 : Mem 32} {P1 P2 : Mem 32 → Prop}
    (h1 : (P1 ⋆ Eq m1) m) (h2 : (P2 ⋆ Eq m2) m1) :
    (P1 ⋆ P2 ⋆ Eq m2) m := by
  have h12 : (P1 ⋆ (P2 ⋆ Eq m2)) m := by
    rw [LeanQbe.T.sep_iff] at h1 h2 ⊢
    rcases h1 with ⟨a1, _, hu1, hi1, hp1, rfl⟩
    rcases h2 with ⟨a2, _, hu2, hi2, hp2, rfl⟩
    refine ⟨a1, a2.union m2, by rw [hu2]; exact hu1, by rw [hu2]; exact hi1, hp1, ?_⟩
    rw [LeanQbe.T.sep_iff]
    exact ⟨a2, m2, rfl, hi2, hp2, rfl⟩
  fperm h12

/-- **Zero-Assumption Bridge `MemHasVerifyingKey` → `VerifyingKeyRegion` (`192` B):**
Carves the `192`-byte `VerifyingKeyRegion` (`32` B compressed `pk` + `160` B `EdwardsPoint` `P`
with all 40 limbs `< 2 ^ 26`) out of any memory satisfying `MemHasVerifyingKey dmem vkPtr pk`. -/
private theorem memHasVerifyingKey_to_verifyingKeyRegion {dmem : Mem 32} {vkPtr : BitVec 32}
    {pk : BitVec 256}
    (hVkNW : vkPtr.toNat + 192 ≤ 2 ^ 32)
    (hVk : MemHasVerifyingKey dmem vkPtr pk) :
    let pkB : Nat → UInt8 := fun i => UInt8.ofBitVec (pk.extractLsb' (8 * i) 8)
    ∃ (A P : ExtPoint) (axW ayW azW atW : Nat → BitVec 32) (rest : Mem 32),
      edPointDecode (bv256ToLEBytes pk) = some A ∧
      P.Valid ∧ P.Equiv A ∧
      Fe2625Bnd (2 ^ 26) axW ∧ Fe2625Bnd (2 ^ 26) ayW ∧
      Fe2625Bnd (2 ^ 26) azW ∧ Fe2625Bnd (2 ^ 26) atW ∧
      feVal axW % p25519 = P.X % p25519 ∧ feVal ayW % p25519 = P.Y % p25519 ∧
      feVal azW % p25519 = P.Z % p25519 ∧ feVal atW % p25519 = P.T % p25519 ∧
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, 192 ≤ (k - vkPtr).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - vkPtr).toNat < 192 → rest.get? k = none) := by
  intro pkB
  rcases hVk with ⟨hPk, A, hDecA, P, hOnC, hZNe, hEqA,
    ⟨lx, hlx, hbx, hvx⟩, ⟨ly, hly, hby, hvy⟩, ⟨lz, hlz, hbz, hvz⟩, ⟨lt, hlt, hbt, hvt⟩⟩
  let axW : Nat → BitVec 32 := fun i => if hi : i < 10 then lx ⟨i, hi⟩ else 0#32
  let ayW : Nat → BitVec 32 := fun i => if hi : i < 10 then ly ⟨i, hi⟩ else 0#32
  let azW : Nat → BitVec 32 := fun i => if hi : i < 10 then lz ⟨i, hi⟩ else 0#32
  let atW : Nat → BitVec 32 := fun i => if hi : i < 10 then lt ⟨i, hi⟩ else 0#32
  have hBnd : ∀ (l : Fin 10 → BitVec 32), (∀ i : Fin 10, (l i).toNat < 2 ^ 26) →
      Fe2625Bnd (2 ^ 26) (fun i => if hi : i < 10 then l ⟨i, hi⟩ else 0#32) := fun l hb i hi => by
    simp only [hi, ↓reduceDIte]; exact hb ⟨i, hi⟩
  have hBX := hBnd lx hbx; have hBY := hBnd ly hby
  have hBZ := hBnd lz hbz; have hBT := hBnd lt hbt
  have hPackLoad : ∀ i < 40, memLoadU32 dmem
      (vkPtr + 32#32 + BitVec.ofNat 32 (4 * i)) (extPack40 axW ayW azW atW i) := by
    have hSubMul4 : ∀ k c, 10 * c ≤ k → 4 * (10 * c) + 4 * (k - 10 * c) = 4 * k := fun k c hle => by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
    intro i hi; unfold extPack40
    by_cases h10 : i < 10
    · simp only [h10, ↓reduceIte, axW, ↓reduceDIte]; exact hlx ⟨i, h10⟩
    · by_cases h20 : i < 20
      · have h10le := Nat.le_of_not_lt h10
        have hs10 : i - 10 < 10 := Nat.sub_lt_left_of_lt_add h10le h20
        simp only [h10, h20, ↓reduceIte, ayW, hs10, ↓reduceDIte]
        have h := hly ⟨i - 10, hs10⟩
        rwa [BitVec.add_assoc (vkPtr + 32#32), show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from
          rfl, ← BitVec.ofNat_add, hSubMul4 i 1 h10le] at h
      · by_cases h30 : i < 30
        · have h20le := Nat.le_of_not_lt h20
          have hs20 : i - 20 < 10 := Nat.sub_lt_left_of_lt_add h20le h30
          simp only [h10, h20, h30, ↓reduceIte, azW, hs20, ↓reduceDIte]
          have h := hlz ⟨i - 20, hs20⟩
          rwa [BitVec.add_assoc (vkPtr + 32#32), show (80#32 : BitVec 32) = BitVec.ofNat 32 80 from
            rfl, ← BitVec.ofNat_add, hSubMul4 i 2 h20le] at h
        · have h30le := Nat.le_of_not_lt h30
          have hs30 : i - 30 < 10 := Nat.sub_lt_left_of_lt_add h30le hi
          simp only [h10, h20, h30, ↓reduceIte, atW, hs30, ↓reduceDIte]
          have h := hlt ⟨i - 30, hs30⟩
          rwa [BitVec.add_assoc (vkPtr + 32#32), show (120#32 : BitVec 32) = BitVec.ofNat 32 120
            from rfl, ← BitVec.ofNat_add, hSubMul4 i 3 h30le] at h
  have hPkGet : ∀ i < 32, dmem.get? (vkPtr + BitVec.ofNat 32 i) = some (pkB i) := fun i hi =>
    mem_loadInt1_get? (hPk i hi)
  obtain ⟨r1, hSep1, hOut1, hIn1⟩ := mem_carve_byte_from dmem vkPtr 32 pkB (by decide) hPkGet
  have hVk32Lt : vkPtr.toNat + 32 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 32 < 192) _) hVkNW
  have hVk32To : (vkPtr + 32#32).toNat = vkPtr.toNat + 32 := bv32_add_ofNat_toNat_ow hVk32Lt
  have hVk160NW : (vkPtr + 32#32).toNat + 160 ≤ 2 ^ 32 := by
    rw [hVk32To, Nat.add_assoc]; exact hVkNW
  have hVk32NW : vkPtr.toNat + 32 ≤ 2 ^ 32 := Nat.le_of_lt hVk32Lt
  have hPackR1 : ∀ i < 40, memLoadU32 r1
      (vkPtr + 32#32 + BitVec.ofNat 32 (4 * i)) (extPack40 axW ayW azW atW i) := fun i hi => by
    have hL := hPackLoad i hi
    unfold memLoadU32 at hL ⊢
    rw [loadInt_eq_of_get?_eq (m1 := r1) (m2 := dmem) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hOut1 _ (disj_sp_le hVk32NW hVk160NW (hVk32To.symm ▸ Nat.le_refl _)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (4 * i)) (nat_mul4_le_of_lt hi)))]
    exact hL
  obtain ⟨rest, hSep2, hOut2, hIn2⟩ :=
    mem_carve_word_from r1 (vkPtr + 32#32) 40 (extPack40 axW ayW azW atW) (by decide) hPackR1
  have hSepAll : (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ Eq rest) dmem := by
    have hCh := carve_sep_chain2 hSep1 hSep2
    unfold VerifyingKeyRegion; rw [extPointRegion_eq_pack40]
    exact chSep hCh
  refine ⟨A, P, axW, ayW, azW, atW, rest, hDecA, ⟨hOnC, hZNe⟩, hEqA,
    hBX, hBY, hBZ, hBT, ?_, ?_, ?_, ?_, hSepAll, ?_, ?_⟩
  · simpa [feVal, axW] using hvx
  · simpa [feVal, ayW] using hvy
  · simpa [feVal, azW] using hvz
  · simpa [feVal, atW] using hvt
  · intro k hk
    have h160 : 160 ≤ (k - (vkPtr + 32#32)).toNat := by
      by_cases hGe : 160 ≤ (k - (vkPtr + 32#32)).toNat
      · exact hGe
      · exfalso
        have hIn := (bv32_in_span_iff hVk160NW).mp (Nat.lt_of_not_ge hGe)
        rw [hVk32To, Nat.add_assoc] at hIn
        have hIn192 := (bv32_in_span_iff hVkNW).mpr
          ⟨Nat.le_trans (Nat.le_add_right _ 32) hIn.1, hIn.2⟩
        exact Nat.not_lt.mpr hk hIn192
    exact (hOut2 k h160).trans (hOut1 k (Nat.le_trans (by decide : 32 ≤ 192) hk))
  · intro k hk
    have hIn := (bv32_in_span_iff hVkNW).mp hk
    by_cases h32 : (k - vkPtr).toNat < 32
    · have hIn32 := (bv32_in_span_iff hVk32NW).mp h32
      have h160 : 160 ≤ (k - (vkPtr + 32#32)).toNat := by
        by_cases hGe : 160 ≤ (k - (vkPtr + 32#32)).toNat
        · exact hGe
        · exfalso
          have hIn2 := (bv32_in_span_iff hVk160NW).mp (Nat.lt_of_not_ge hGe)
          rw [hVk32To] at hIn2
          exact Nat.not_lt.mpr hIn2.1 hIn32.2
      exact (hOut2 k h160).trans (hIn1 k h32)
    · have hNotIn32 : ¬ (vkPtr.toNat ≤ k.toNat ∧ k.toNat < vkPtr.toNat + 32) :=
        fun h => h32 ((bv32_in_span_iff hVk32NW).mpr h)
      have hGe32 : vkPtr.toNat + 32 ≤ k.toNat :=
        Nat.le_of_not_lt fun hlt => hNotIn32 ⟨hIn.1, hlt⟩
      have hLt160 : (k - (vkPtr + 32#32)).toNat < 160 :=
        (bv32_in_span_iff hVk160NW).mpr
          ⟨hVk32To.symm ▸ hGe32, by rw [hVk32To, Nat.add_assoc]; exact hIn.2⟩
      exact hIn2 k hLt160

/-- Projective invariance of `edIsSmallOrder`. -/
private theorem edIsSmallOrder_of_equiv {P A : ExtPoint}
    (hPV : P.Valid) (hAV : A.Valid) (hEq : P.Equiv A) :
    edIsSmallOrder P ↔ edIsSmallOrder A := by
  have h8 := edPointMul8_congr hPV hAV hEq
  exact ⟨fun hS => extPointEquiv_trans (edPointMul8_valid hPV) (extPointEquiv_symm h8) hS,
    fun hS => extPointEquiv_trans (edPointMul8_valid hAV) h8 hS⟩

private theorem verifyRawRCalcSpec_implies_straus_bridge
    {prehashed : Bool} {pkBytes rBytes sBytes msg : List UInt8} {P A : ExtPoint}
    (hPV : P.Valid) (hAV : A.Valid) (hPEq : P.Equiv A)
    (hSLt : leBytesToNat sBytes < edL)
    (hSpec : VerifyRawRCalcSpec prehashed pkBytes rBytes sBytes msg P rBytes) :
    let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
    let S := leBytesToNat sBytes
    let h := leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL
    ∃ R' : ExtPoint,
      R'.Valid ∧ edPointEncode R' = rBytes ∧
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) := by
  intro domPrefix S h
  rcases hSpec with ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, hEnc⟩
  have hTailH : ∀ j, i0 < j → j < 256 → i8Val (hNaf j) = 0 := fun j h1 h2 => by
    rw [(hTails j h1 h2).1]; rfl
  have hTailS : ∀ j, i0 < j → j < 256 → i8Val (sNaf j) = 0 := fun j h1 h2 => by
    rw [(hTails j h1 h2).2]; rfl
  have hNegPV := edPointNeg_valid hPV; have hNegAV := edPointNeg_valid hAV
  obtain ⟨hPP, hPEq1, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegPV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  obtain ⟨hPA, hAEq1, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegAV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  have hZ1 : edZMul (nafSum hNaf) (edPointNeg A) = edNMul h (edPointNeg A) := by rw [hSumH]; rfl
  have hZ2 : edZMul (nafSum sNaf) edPointBase = edNMul S edPointBase := by rw [hSumS]; rfl
  have hZ1P : edZMul (nafSum hNaf) (edPointNeg P) = edNMul h (edPointNeg P) := by rw [hSumH]; rfl
  rw [hZ1P, hZ2] at hPEq1; rw [hZ1, hZ2] at hAEq1
  have hEncA : rBytes = edPointEncode (projAsExt (strausLoopSpec hNaf sNaf (edPointNeg A)
      edPointBase i0 edPointNeutral)) := by
    have hAddEq := edPointAdd_congr (edNMul_valid hNegPV h) (edNMul_valid hNegAV h)
      (edNMul_valid edPointBase_valid S) (edNMul_valid edPointBase_valid S)
      (edNMul_congr hNegPV hNegAV (edPointNeg_congr hPV hAV hPEq) h) (extPointEquiv_refl _)
    rw [hEnc, edPointEncode_congr hPP hPA (extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid hNegAV h) (edNMul_valid edPointBase_valid S))
      (extPointEquiv_trans (edPointAdd_valid (edNMul_valid hNegPV h)
        (edNMul_valid edPointBase_valid S)) hPEq1 hAddEq) (extPointEquiv_symm hAEq1))]
  have hS256 : S < 2 ^ 256 := Nat.lt_trans hSLt (by decide +kernel)
  have hH256 : h < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ edL_pos) (by decide +kernel)
  have hAddComm : (edPointAdd (edNMul h (edPointNeg A)) (edNMul S edPointBase)).Equiv
      (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) :=
    extPointEquiv_trans (edPointAdd_valid (edNMul_valid edPointBase_valid S)
        (edNMul_valid hNegAV h)) (edPointAdd_comm _ _)
      (edPointAdd_congr (edNMul_valid edPointBase_valid S) (edScalarmult_valid edPointBase_valid S)
        (edNMul_valid hNegAV h) (edScalarmult_valid hNegAV h)
        (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hS256))
        (extPointEquiv_symm (edScalarmult_equiv_edNMul hNegAV hH256)))
  exact ⟨_, hPA, hEncA.symm, extPointEquiv_trans
    (edPointAdd_valid (edNMul_valid hNegAV h) (edNMul_valid edPointBase_valid S)) hAEq1 hAddComm⟩

/-! ## 3. Obligation 1 (`PC_VERIFYING_KEY_NEW` = `0x6001_1232`) — Zero-Assumption Decompress -/

/-- **ZERO-ASSUMPTION Machine-Code Execution of Obligation 1 (`PC_VERIFYING_KEY_NEW`):**
For ANY burned-in key slot `k : Fin 4` and ANY valid M-mode call state at `PC_VERIFYING_KEY_NEW`
with `ValidLeafCallFrame` + `InSramSpan (spVal + 1040#32) 164` + `memLoadPk32`, directly executes
`bao1xBoot0_decompress_correct` (`391` insns, `36` callees, zero MMIO) and proves `tag = 1#32`,
`rfc8032Ed25519phOracle.validPubkey`, and full `MemHasExtPoint160` (all 40 limbs `< 2 ^ 26`)! -/
private theorem mem_carve_rodata_3 {dmem0 r : Mem 32} (hLay : Bao1xMmioMemLayout dmem0)
    (hRomAg : ∀ off len, off + len ≤ RODATA_BASEPOINT_L_OFF →
      ∀ i < len, r.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
        dmem0.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i)) :
    ∃ r3 : Mem 32,
      ((CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r3) r := by
  obtain ⟨r1, hS1, hO1, _⟩ :=
    mem_carve_rodata dmem0 r RODATA_FE2625_ONE_OFF 40 hLay (by decide) (hRomAg _ _ (by decide))
  obtain ⟨r2, hS2, hO2, _⟩ :=
    mem_carve_rodata dmem0 r1 RODATA_EDWARDS_D_OFF 40 hLay (by decide) (fun i hi => by
      rw [hO1 _ (disj_sp_le (by decide) (by decide) (by decide) hi)]
      exact hRomAg _ _ (by decide) i hi)
  obtain ⟨r3, hS3, _, _⟩ :=
    mem_carve_rodata dmem0 r2 RODATA_SQRT_M1_OFF 40 hLay (by decide) (fun i hi => by
      rw [hO2 _ (disj_sp_le (by decide) (by decide) (by decide) hi),
          hO1 _ (disj_sp_le (by decide) (by decide) (by decide) hi)]
      exact hRomAg _ _ (by decide) i hi)
  exact ⟨r3, chSep (carve_sep_chain2 (carve_sep_chain2 hS1 hS2) hS3)⟩

private theorem mem_carve_rodata_4 {dmem0 r : Mem 32} (hLay : Bao1xMmioMemLayout dmem0)
    (hRomAg : ∀ off len, off + len ≤ bao1xBoot0Size →
      ∀ i < len, r.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
        dmem0.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i)) :
    ∃ r4 : Mem 32,
      ((CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r4) r := by
  obtain ⟨rL, hSL, hOL, _⟩ :=
    mem_carve_rodata dmem0 r RODATA_BASEPOINT_L_OFF 36 hLay (by decide) (hRomAg _ _ (by decide))
  obtain ⟨r4, hS3⟩ := mem_carve_rodata_3 hLay (r := rL) fun off len hLe i hi => by
    have hFit : off + len ≤ bao1xBoot0Size := Nat.le_trans hLe (by decide)
    have hOff : (BOOT0_START + BitVec.ofNat 32 off).toNat = 0x6000_0000 + off :=
      bv32_add_ofNat_toNat_ow (Nat.lt_of_le_of_lt (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_add_right off len) hFit) _) (by decide))
    have hLTo : (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF).toNat =
        0x6000_0000 + RODATA_BASEPOINT_L_OFF := by decide
    have hEnd : (BOOT0_START + BitVec.ofNat 32 off).toNat + len ≤
        (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF).toNat := by
      rw [hOff, hLTo, Nat.add_assoc]; exact Nat.add_le_add_left hLe _
    rw [hOL _ (disj_sp_ge (by decide) (Nat.le_trans hEnd (by decide)) hEnd hi)]
    exact hRomAg off len hFit i hi
  exact ⟨r4, chSep (carve_sep_chain2 hSL hS3)⟩

private theorem sp_vk_disj_dom {spVal : BitVec 32} (hSpLo : SRAM_BASE.toNat ≤ spVal.toNat)
    (hVkTo : (spVal + 408#32).toNat = spVal.toNat + 408) :
    (spVal + 408#32).toNat + 192 ≤
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
    (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤
      (spVal + 408#32).toNat :=
  Or.inr (Nat.le_trans (by decide) (nat_le_of_eq_add hSpLo hVkTo))

private theorem sig64_take32 (sigB : Nat → UInt8) :
    ((List.range 64).map sigB).take 32 = (List.range 32).map sigB := by
  rw [← List.map_take, show (List.range 64).take 32 = List.range 32 by decide]

private theorem sig64_drop32 (sigB : Nat → UInt8) :
    ((List.range 64).map sigB).drop 32 = (List.range 32).map (fun i => sigB (32 + i)) := by
  rw [← List.map_drop, show (List.range 64).drop 32 = (List.range 32).map (32 + ·) by decide,
      List.map_map]; rfl

private theorem bao1xBoot0_rfc8032_obligation1_decompress_exec (env : MmioEnv 32)
    (k : Fin 4) (spVal : BitVec 32) (stFromCall : MmioState 32)
    (hFrame : ValidLeafCallFrame stFromCall 0x6000_ad70#32 LEAF_STACK_BYTES)
    (hSp : stFromCall.mach.data.regs.get .sp = spVal)
    (hOutSram : InSramSpan (spVal + 1040#32) 164)
    (hPc : stFromCall.mach.pc = pc64 PC_VERIFYING_KEY_NEW)
    (hRa : stFromCall.mach.data.regs.get .ra = 0x6000_ad70#32)
    (hA0 : stFromCall.mach.data.regs.get .a0 = spVal + 1040#32)
    (hA1 : stFromCall.mach.data.regs.get .a1 = spVal + 1320#32)
    (hPk : memLoadPk32 stFromCall.mach.data.dmem (spVal + 1320#32) (bao1xBoot0Pubkeys k).pk) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0Steps env n stFromCall st' ∧
      st'.mmioLog = stFromCall.mmioLog ∧
      st'.mach.pc = pc64 0x6000_ad70#32 ∧
      st'.mach.data.regs.get .sp = spVal ∧
      memLoadU32 st'.mach.data.dmem (spVal + 1040#32) 1#32 ∧
      rfc8032Ed25519phOracle.validPubkey (bao1xBoot0Pubkeys k).pk ∧
      ∃ A : ExtPoint,
        edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys k).pk) = some A ∧
        MemHasExtPoint160 st'.mach.data.dmem (spVal + 1040#32 + 4#32) A := by
  rcases hFrame with ⟨hLay, hSram, hSpAlB, hSpLo, hSpHi, _⟩
  rw [hSp] at hSpAlB hSpLo hSpHi
  have hSpAl : spVal.toNat % 4 = 0 := bv32_isAligned_w32_mod4 hSpAlB
  have hSpLo2448 : SRAM_BASE.toNat + 2448 ≤ spVal.toNat :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 2448 ≤ LEAF_STACK_BYTES) _) hSpLo
  have hSpLo0 : SRAM_BASE.toNat ≤ spVal.toNat := Nat.le_trans (Nat.le_add_right _ _) hSpLo2448
  let spBase : BitVec 32 := spVal - 2448#32
  obtain ⟨_, hSpEq, hSpBaseSram, hSpBaseNW, hSpBaseAl, hSpLeVal⟩ :=
    bv32_sub_sram_setup hSpLo2448 hSpHi hSpAl (by decide)
  have hOutTo : (spVal + 1040#32).toNat = spVal.toNat + 1040 := bv32_add_sram_off hSpHi (by decide)
  have hPkTo : (spVal + 1320#32).toNat = spVal.toNat + 1320 := bv32_add_sram_off hSpHi (by decide)
  have hOutNW : (spVal + 1040#32).toNat + 164 < 2 ^ 32 := sram_off_nw hOutTo hSpHi (by decide)
  have hPkNW : (spVal + 1320#32).toNat + 32 < 2 ^ 32 := sram_off_nw hPkTo hSpHi (by decide)
  let pkB : Nat → UInt8 := fun i =>
    UInt8.ofBitVec ((bao1xBoot0Pubkeys k).pk.extractLsb' (8 * i) 8)
  obtain ⟨stackW, r1, hS1, hOut1, _⟩ :=
    mem_carve_sram_words_from stFromCall.mach.data.dmem stFromCall.mach.data.dmem
      spBase 612 hSram hSpBaseSram (fun _ _ => rfl)
  obtain ⟨outW, r2, hS2, hOut2, _⟩ :=
    mem_carve_sram_words_from stFromCall.mach.data.dmem r1 (spVal + 1040#32) 41 hSram hOutSram
      (fun i hi => hOut1 _ (disj_sp_le (Nat.le_of_lt hSpBaseNW) (Nat.le_of_lt hOutNW)
        (nat_le_of_eq_add hSpLeVal hOutTo) hi))
  obtain ⟨r3, hS3, hOut3, _⟩ :=
    mem_carve_byte_from r2 (spVal + 1320#32) 32 pkB (by decide) (fun i hi => by
      rw [hOut2 _ (disj_sp_le (Nat.le_of_lt hOutNW) (Nat.le_of_lt hPkNW)
            (by rw [hOutTo, hPkTo]; exact nat_off_le (by decide)) hi),
          hOut1 _ (disj_sp_le (Nat.le_of_lt hSpBaseNW) (Nat.le_of_lt hPkNW)
            (nat_le_of_eq_add hSpLeVal hPkTo) hi)]
      exact mem_loadInt1_get? (hPk i hi))
  obtain ⟨r6, hSRo⟩ := mem_carve_rodata_3 hLay (r := r3) fun off len hLe i hi => by
    have hFit : off + len ≤ bao1xBoot0Size := Nat.le_trans hLe (by decide)
    rw [hOut3 _ (disj_rom_sram (nat_le_of_eq_add hSpLo0 hPkTo) (Nat.le_of_lt hPkNW) hFit hi),
        hOut2 _ (disj_rom_sram hOutSram.1 (Nat.le_of_lt hOutNW) hFit hi),
        hOut1 _ (disj_rom_sram hSpBaseSram.1 (Nat.le_of_lt hSpBaseNW) hFit hi)]
  have hOutSplit : (CryptoRegionV2.word (spVal + 1040#32) 41 outW).asSep =
      (CryptoRegionV2.word (spVal + 1040#32) 1 outW).asSep ⋆
      ExtPointRegion (spVal + 1040#32 + 4#32)
        (fun i => outW (1 + i)) (fun i => outW (11 + i))
        (fun i => outW (21 + i)) (fun i => outW (31 + i)) := by
    have hSub1 : ∀ k c, 10 * c ≤ k → (1 + 10 * c) + (k - 10 * c) = 1 + k := fun k c hle => by
      rw [Nat.add_assoc, Nat.add_sub_cancel' hle]
    rw [wordRegionV2_split_at (spVal + 1040#32) 1 40 outW (by decide),
        show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl, extPointRegion_eq_pack40]
    exact congrArg ((CryptoRegionV2.word (spVal + 1040#32) 1 outW).asSep ⋆ ·)
      (wordRegionV2_congr (spVal + 1040#32 + 4#32) 40 _ _ fun i _ => by
        unfold extPack40
        by_cases h10 : i < 10
        · simp [h10]
        · by_cases h20 : i < 20
          · simp [h10, h20, hSub1 i 1 (Nat.le_of_not_lt h10)]
          · by_cases h30 : i < 30
            · simp [h10, h20, h30, hSub1 i 2 (Nat.le_of_not_lt h20)]
            · simp [h10, h20, h30, hSub1 i 3 (Nat.le_of_not_lt h30)])
  have hMem : stFromCall.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 612 stackW).asSep ⋆
      (CryptoRegionV2.word (spVal + 1040#32) 1 outW).asSep ⋆
      ExtPointRegion (spVal + 1040#32 + 4#32)
        (fun i => outW (1 + i)) (fun i => outW (11 + i))
        (fun i => outW (21 + i)) (fun i => outW (31 + i)) ⋆
      (CryptoRegionV2.byte (spVal + 1320#32) 32 pkB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r6 := by
    have hAll := carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2 hS1 hS2) hS3) hSRo
    rw [hOutSplit] at hAll; exact chSep hAll
  obtain ⟨n, st', stackW', xW, yW, zW, tW, hB, hLog, hPc', hSp', _, hMem', hValid, hCompl, _, _⟩ :=
    bao1xBoot0_decompress_correct env stFromCall (Eq r6) spBase (spVal + 1040#32) (spVal + 1320#32)
      0x6000_ad70#32 stackW outW (fun i => outW (1 + i)) (fun i => outW (11 + i))
      (fun i => outW (21 + i)) (fun i => outW (31 + i)) pkB
      hPc (hSp.trans hSpEq) hA0 hA1 hRa (by decide) hSpBaseAl hSpBaseNW
      (bv32_add_mod4 hSpAl (by decide) hOutTo) hOutNW (Nat.le_of_lt hPkNW) hMem
  obtain ⟨A, hDecA, _, _, _, _, hStrictPk⟩ := bao1xBoot0_pubkeys_valid_ed25519 k
  have hPkMap : (List.range 32).map pkB = bv256ToLEBytes (bao1xBoot0Pubkeys k).pk :=
    (bv256ToLEBytes_eq_map _).symm
  obtain ⟨hTag1, hResEq⟩ := hCompl A (by rw [hPkMap]; exact hDecA)
  have hResTrue : (dalekDecompressSpec pkB).1 = true := by
    cases hb : (dalekDecompressSpec pkB).1
    · simp [hb] at hTag1
    · rfl
  obtain ⟨hXT, hYT, hZT, hTT, hXEq, hYEq, hZEq, hTEq, hRV, hRZ, _, _, _⟩ := hValid hResTrue
  let frOut := (CryptoRegionV2.word spBase 612 stackW').asSep ⋆
    (CryptoRegionV2.word (spVal + 1040#32) 1 (fun _ =>
      if (dalekDecompressSpec pkB).1 then 1#32 else 0#32)).asSep ⋆
    (CryptoRegionV2.byte (spVal + 1320#32) 32 pkB).asSep ⋆
    (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
    (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
    (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r6
  have hTagLoad : memLoadU32 st'.mach.data.dmem (spVal + 1040#32) 1#32 := by
    have hT : ((CryptoRegionV2.word (spVal + 1040#32) 1 (fun _ => 1#32)).asSep ⋆
        ((CryptoRegionV2.word spBase 612 stackW').asSep ⋆
         ExtPointRegion (spVal + 1040#32 + 4#32) xW yW zW tW ⋆
         (CryptoRegionV2.byte (spVal + 1320#32) 32 pkB).asSep ⋆
         (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
         (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r6)) st'.mach.data.dmem := by
      rw [hTag1] at hMem'; exact chSep hMem'
    simpa [BitVec.add_zero] using memLoadU32_of_wordRegionV2 (by decide) hT 0 (by decide)
  have hExtMem : (ExtPointRegion (spVal + 1040#32 + 4#32) xW yW zW tW ⋆ frOut)
      st'.mach.data.dmem := by
    dsimp only [frOut]; exact chSep hMem'
  have hExt160 : MemHasExtPoint160 st'.mach.data.dmem (spVal + 1040#32 + 4#32) A :=
    memHasExtPoint160_of_extPointRegion (P := (dalekDecompressSpec pkB).2) hExtMem hRV
      (by rw [hResEq]; exact extPointEquiv_refl A)
      (fe2625Bnd26_of_tight hXT) (fe2625Bnd26_of_tight hYT)
      (fe2625Bnd26_of_tight hZT) (fe2625Bnd26_of_tight hTT)
      (by rw [hXEq, Nat.mod_eq_of_lt hRV.1.1])
      (by rw [hYEq, Nat.mod_eq_of_lt hRV.1.2.1])
      (by rw [hZEq, hRZ, Nat.mod_eq_of_lt (by decide : 1 < p25519)])
      (by rw [hTEq, Nat.mod_eq_of_lt hRV.1.2.2.2.1])
  exact ⟨n, st', hB, hLog, hPc', hSp'.trans hSpEq.symm, hTagLoad,
    rfc8032Ed25519phStrictOracle_refines_validPubkey _ hStrictPk, A, hDecA, hExt160⟩

/-- **Obligation 1 of `sigCheckCallContract_mk_rfc8032` (`PC_VERIFYING_KEY_NEW` = `0x6001_1232`):**
Directly discharges `SigCheckRunContract.fromBytes_ok` for `rfc8032Ed25519phOracle` from
`bao1xBoot0_rfc8032_obligation1_decompress_exec` + `firstReturnSteps_unique`. -/
theorem bao1xBoot0_rfc8032_obligation1_decompress {env : MmioEnv 32}
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
    {dmem0 : Mem 32} {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet)
    (hOutSram : InSramSpan (spVal + 1040#32) 164)
    (hFirstRet : hRun.disc ≠ 0#32 → ∀ n st',
      Boot0Steps env n hRun.stFromCall st' →
      st'.mach.pc = pc64 0x6000_ad70#32 →
      st'.mmioLog = hRun.stFromCall.mmioLog →
      st'.mach.data.regs.get .sp = spVal →
      FirstReturnSteps env n 0x6000_ad70#32 hRun.stFromCall st') :
    ValidLeafCallFrame hRun.stFromCall 0x6000_ad70#32 LEAF_STACK_BYTES →
    DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
      (spVal + 1040#32) 164 →
    DisjointFromStack (hRun.stFromCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
      (spVal + 1320#32) 32 →
    NormalReturnSteps env hRun.nFrom PC_VERIFYING_KEY_NEW 0x6000_ad70#32
      hRun.stFromCall hRun.stFromRet →
    hRun.stFromCall.mach.data.regs.get .a0 = spVal + 1040#32 →
    hRun.stFromCall.mach.data.regs.get .a1 = spVal + 1320#32 →
    memLoadPk32 hRun.stFromCall.mach.data.dmem (spVal + 1320#32) (bao1xBoot0Pubkeys hRun.k).pk →
    memLoadU32 hRun.stFromRet.mach.data.dmem (spVal + 1040#32) hRun.disc →
    hRun.disc ≠ 0#32 →
    rfc8032Ed25519phOracle.validPubkey (bao1xBoot0Pubkeys hRun.k).pk ∧
    ∃ A : ExtPoint,
      edPointDecode (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk) = some A ∧
      MemHasExtPoint160 hRun.stFromRet.mach.data.dmem (spVal + 1040#32 + 4#32) A := by
  intro hFrame _ _ hNorm hA0 hA1 hPk _ hDiscNz
  obtain ⟨n, st', hB, hLog, hPc', hSp', _, hValPk, A, hDecA, hExt160⟩ :=
    bao1xBoot0_rfc8032_obligation1_decompress_exec env hRun.k spVal hRun.stFromCall
      hFrame hRun.hFromSp hOutSram hNorm.2.2.1 hNorm.2.2.2.1 hA0 hA1 hPk
  have hStEq : hRun.stFromRet = st' :=
    (firstReturnSteps_unique (normalReturnSteps_to_firstReturnSteps hNorm)
      (hFirstRet hDiscNz n st' hB hPc' hLog hSp')).2
  rw [hStEq]; exact ⟨hValPk, A, hDecA, hExt160⟩

/-! ## 4. MMIO Consistency Bridges & Obligations 2 & 3 (`verify_prehashed`, `verify_strict`) -/

private theorem hasOrderedMmio_mem_of_mem {log evs : List (MmioEvent 32)} {e : MmioEvent 32}
    (hOrd : HasOrderedMmio log evs) (he : e ∈ evs) : e ∈ log := by
  induction evs generalizing log with
  | nil => cases he
  | cons x rest ih =>
    cases rest with
    | nil => simp only [List.mem_singleton] at he; subst he; exact hOrd
    | cons y rest' =>
      obtain ⟨pfx, sfx, rfl, hTail⟩ := hOrd
      rcases List.mem_cons.mp he with rfl | hIn
      · exact List.mem_append_right pfx (List.mem_cons_self ..)
      · exact List.mem_append_left _ (ih hTail hIn)

private theorem digest56_mem_combohashDigestReadEvents (d : List UInt8) :
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32) (bytesU32LEAt d 56) 32 ∈
      combohashDigestReadEvents d := by
  unfold combohashDigestReadEvents; rw [List.mem_flatten]
  refine ⟨_, List.mem_map.mpr ⟨7, List.mem_range.mpr (by decide), rfl⟩, ?_⟩
  simp [show 8 * 7 = 56 from rfl]

private theorem digestJ_mem_combohashDigestReadEventsAsc (d : List UInt8) (j : Nat) (hj : j < 16) :
    MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
      (bytesU32LEAt d (4 * j)) 32 ∈ combohashDigestReadEventsAsc d :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- Bridge `Boot0ValidateSound.CombohashPrehashedConsistent` directly into
`Boot0Ed25519OuterBase.PrehashedMmioConsistent` (zero assumptions). -/
private theorem combohashPrehashedConsistent_to_prehashedMmio {env : MmioEnv 32} {n : Nat}
    {stCall stObs : MmioState 32} {payload hMsg : List UInt8}
    (h : CombohashPrehashedConsistent env n stCall stObs payload hMsg) :
    PrehashedMmioConsistent stCall stObs payload hMsg := by
  rcases h with ⟨_, pfxPre, pfxChal, hLog, hSegPre, hSegChal⟩
  exact ⟨pfxPre, pfxChal, hLog,
    hasOrderedMmio_mem_of_mem hSegPre.2.1 (digest56_mem_combohashDigestReadEvents _),
    fun j hj v hv => hSegPre.2.2 ⟨j, hj⟩ v hv,
    hasOrderedMmio_mem_of_mem hSegChal.2.1
      (digestJ_mem_combohashDigestReadEventsAsc _ 0 (by decide)),
    hasOrderedMmio_mem_of_mem hSegChal.2.1
      (digestJ_mem_combohashDigestReadEventsAsc _ 14 (by decide)),
    fun j hj v hv => hSegChal.2.2 ⟨j, hj⟩ v hv⟩

/-- Bridge `Boot0ValidateSound.CombohashStrictConsistent` directly into
`Boot0Ed25519OuterBase.StrictMmioConsistent` (zero assumptions). -/
private theorem combohashStrictConsistent_to_strictMmio {env : MmioEnv 32} {n : Nat}
    {stCall stObs : MmioState 32} {hMsg : List UInt8}
    (h : CombohashStrictConsistent env n stCall stObs hMsg) :
    StrictMmioConsistent stCall stObs hMsg := by
  rcases h with ⟨_, pfxChal, hLog, hSegChal⟩
  exact ⟨pfxChal, hLog, fun j hj v hv => hSegChal.2.2 ⟨j, hj⟩ v hv⟩

/-- **Obligation 2 of `sigCheckCallContract_mk_rfc8032` (`PC_VERIFY_PREHASHED` = `0x6000_6c72`):**
Composes ZERO-ASSUMPTION `bao1xBoot0_internalSignature_tryFrom_correct`, ZERO-ASSUMPTION
`bao1xBoot0_sha512_finalize_framed`, `bao1xBoot0_verify_prehashed_sound`, projective equivalence,
and `ed25519_straus_implies_verify_prehashed` — parameterized **ONLY** over trace-scoped
`VerifyRawContract`! -/
private theorem bao1xBoot0_rfc8032_obligation2_verifyPrehashed {env : MmioEnv 32}
    (vr : VerifyRawContract env) (hVrStack : vr.stackWords ≤ 4016)
    (hLive : CombohashDriver.CombohashDoneLiveness env)
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
    {dmem0 : Mem 32} {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet)
    (hSpSig : hRun.stSigCall.mach.data.regs.get .sp = spVal)
    (hFirstRet : ∀ k st',
      Boot0Steps env k hRun.stSigCall st' →
      st'.mach.pc = pc64 0x6000_b66a#32 →
      st'.mach.data.regs.get .sp = spVal →
      (∃ pfx, st'.mmioLog = pfx ++ hRun.stSigCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) →
      FirstReturnSteps env k 0x6000_b66a#32 hRun.stSigCall st') :
    ∀ (payload : List UInt8),
      ValidLeafCallFrame hRun.stSigCall 0x6000_b66a#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 408#32) 192 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 808#32) 168 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 744#32) 64 →
      NormalReturnSteps env hRun.nSig PC_VERIFY_PREHASHED 0x6000_b66a#32
        hRun.stSigCall hRun.stSigRet →
      hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 →
      hRun.stSigCall.mach.data.regs.get .a1 = spVal + 808#32 →
      hRun.stSigCall.mach.data.regs.get .a2 = spVal + 744#32 →
      MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
        (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature →
      Sha512HasherHolds hRun.stSigCall.mmioLog hRun.stSigCall.mach.data.dmem
        (spVal + 808#32) payload →
      CombohashPrehashedConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet payload
        (ed25519phDom2 1 [] ++ (bv512ToLEBytes hdr.signature).take 32 ++
          bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ sha512 payload) →
      hRun.stSigRet.mach.data.regs.get .a0 = 0#32 →
      ed25519phVerifySpec (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk)
        (bv512ToLEBytes hdr.signature) [] payload := by
  intro payload hFrame _ _ _ hNorm hA0 hA1 hA2 hVk hSig hHash hCh hRes0
  rcases hFrame with ⟨hLay, hSram, hSpAlB, hSpLo, hSpHi, _⟩
  rw [hSpSig] at hSpAlB hSpLo hSpHi
  have hSpAl : spVal.toNat % 4 = 0 := bv32_isAligned_w32_mod4 hSpAlB
  have hSpLo0 : SRAM_BASE.toNat ≤ spVal.toNat := Nat.le_trans (Nat.le_add_right _ _) hSpLo
  let calWords : Nat := 4016; let spCal : BitVec 32 := spVal - 16384#32
  obtain ⟨_, hSpEq, hSpCalSram, hSpCalNW, hSpCalAl, hSpLeVal⟩ :=
    bv32_sub_sram_setup (k := 16384) hSpLo hSpHi hSpAl (by decide)
  have hVkTo : (spVal + 408#32).toNat = spVal.toNat + 408 := bv32_add_sram_off hSpHi (by decide)
  have hSigTo : (spVal + 744#32).toNat = spVal.toNat + 744 := bv32_add_sram_off hSpHi (by decide)
  have hHTo : (spVal + 808#32).toNat = spVal.toNat + 808 := bv32_add_sram_off hSpHi (by decide)
  have hVkNW : (spVal + 408#32).toNat + 192 < 2 ^ 32 := sram_off_nw hVkTo hSpHi (by decide)
  have hSigNW : (spVal + 744#32).toNat + 64 < 2 ^ 32 := sram_off_nw hSigTo hSpHi (by decide)
  have hHNW : (spVal + 808#32).toNat + 168 < 2 ^ 32 := sram_off_nw hHTo hSpHi (by decide)
  have hSpCalNW' : spCal.toNat + 16384 ≤ 2 ^ 32 := Nat.le_of_lt hSpCalNW
  obtain ⟨stTotW, rStack, hSStack, hOutStack, _⟩ :=
    mem_carve_sram_words_from hRun.stSigCall.mach.data.dmem hRun.stSigCall.mach.data.dmem
      spCal (calWords + 80) hSram hSpCalSram (fun _ _ => rfl)
  have hVkAg : ∀ i < 192, rStack.get? (spVal + 408#32 + BitVec.ofNat 32 i) =
      hRun.stSigCall.mach.data.dmem.get? (spVal + 408#32 + BitVec.ofNat 32 i) := fun i hi =>
    hOutStack _ (disj_sp_le hSpCalNW' (Nat.le_of_lt hVkNW) (nat_le_of_eq_add hSpLeVal hVkTo) hi)
  obtain ⟨A, P, axW, ayW, azW, atW, r2, hDecA, hPV, hPEqA, hBX, hBY, hBZ, hBT,
    hAX, hAY, hAZ, hAT, hSVk, hOut2, _⟩ := memHasVerifyingKey_to_verifyingKeyRegion
      (Nat.le_of_lt hVkNW) (memHasVerifyingKey_of_agree hVkAg hVk)
  let hasherBs := CombohashDriver.sha512HasherStateBytes payload
  have hHB : hasherBs = sha512HasherStateBytes payload := rfl
  have hHLen : hasherBs.length = 168 := by
    unfold hasherBs CombohashDriver.sha512HasherStateBytes
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, List.length_replicate, List.length_drop]
    have hrem : payload.length - 128 * (payload.length / 128) = payload.length % 128 :=
      Nat.sub_eq_of_eq_add' (Nat.div_add_mod payload.length 128).symm
    have hmod : payload.length % 128 ≤ 128 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    rw [hrem, Nat.add_assoc (4 + 4 + 16 + 4 + 4), Nat.add_sub_cancel' hmod]
  let hasherW : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt hasherBs (4 * j)
  obtain ⟨r3, hSH, hOut3, _⟩ := mem_carve_at r2 (spVal + 808#32) hasherBs
    (by rw [hHLen]; decide) (fun i hi => by
      have hi' : i < 168 := hHLen ▸ hi
      rw [hOut2 _ (disj_sp_le (Nat.le_of_lt hVkNW) (Nat.le_of_lt hHNW)
            (by rw [hVkTo, hHTo]; exact nat_off_le (by decide)) hi'),
          hOutStack _ (disj_sp_le hSpCalNW' (Nat.le_of_lt hHNW)
            (nat_le_of_eq_add hSpLeVal hHTo) hi')]
      have hMb := mem_loadInt1_get? (hHash.1 i (hHB ▸ hi))
      rw [← hHB] at hMb
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hMb)
  rw [← wordRegionV2_bytesU32LEAt (spVal + 808#32) 42 hasherBs hHLen] at hSH
  let sigB : Nat → UInt8 := fun i => UInt8.ofBitVec (hdr.signature.extractLsb' (8 * i) 8)
  obtain ⟨r4, hSSig, hOut4, _⟩ :=
    mem_carve_byte_from r3 (spVal + 744#32) 64 sigB (by decide) (fun i hi => by
      rw [hOut3 _ (by
            rw [hHLen]; exact disj_sp_ge (Nat.le_of_lt hHNW) (Nat.le_of_lt hSigNW)
              (by rw [hSigTo, hHTo]; exact nat_off_le (by decide)) hi),
          hOut2 _ (disj_sp_le (Nat.le_of_lt hVkNW) (Nat.le_of_lt hSigNW)
            (by rw [hVkTo, hSigTo]; exact nat_off_le (by decide)) hi),
          hOutStack _ (disj_sp_le hSpCalNW' (Nat.le_of_lt hSigNW)
            (nat_le_of_eq_add hSpLeVal hSigTo) hi)]
      exact mem_loadInt1_get? (hSig i hi))
  obtain ⟨r5, hSRoL, _, _⟩ :=
    mem_carve_rodata hRun.stSigCall.mach.data.dmem r4 RODATA_BASEPOINT_L_OFF 36 hLay (by decide)
      (fun i hi => by
        have hO3 : hasherBs.length ≤
            (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF + BitVec.ofNat 32 i -
              (spVal + 808#32)).toNat := by
          rw [hHLen]; exact disj_rom_sram (nat_le_of_eq_add hSpLo0 hHTo)
            (Nat.le_of_lt hHNW) (by decide) hi
        rw [hOut4 _ (disj_rom_sram (nat_le_of_eq_add hSpLo0 hSigTo)
              (Nat.le_of_lt hSigNW) (by decide) hi), hOut3 _ hO3,
            hOut2 _ (disj_rom_sram (nat_le_of_eq_add hSpLo0 hVkTo)
              (Nat.le_of_lt hVkNW) (by decide) hi),
            hOutStack _ (disj_rom_sram hSpCalSram.1 hSpCalNW' (by decide) hi)])
  let pkB : Nat → UInt8 := fun i =>
    UInt8.ofBitVec ((bao1xBoot0Pubkeys hRun.k).pk.extractLsb' (8 * i) 8)
  have hChRest := carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2 hSVk hSH) hSSig) hSRoL
  have hLayF : LayoutPreservingFrame spCal (calWords + 80)
      (VerifyingKeyRegion (spVal + 408#32) pkB axW ayW azW atW ⋆
       (CryptoRegionV2.word (spVal + 808#32) 42 hasherW).asSep ⋆
       (CryptoRegionV2.byte (spVal + 744#32) 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5) := by
    apply layoutPreservingFrame_of_sep_eq hLay hSpCalSram
    intro m hm k hk
    have hEqM : m = rStack := by
      unfold VerifyingKeyRegion at hm hChRest
      rw [extPointRegion_eq_pack40] at hm hChRest
      exact sep_det_pair (sep_det_pair (sep_det_pair (sep_det_pair
        (sep_det_pair (sep_det_eq _) (sep_det_eq _)) (sep_det_eq _))
        (sep_det_eq _)) (sep_det_eq _)) (sep_det_eq _) m rStack hm hChRest
    rw [hEqM]; exact hOutStack k hk
  have hMem : hRun.stSigCall.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords stTotW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 80
        (fun i => stTotW (calWords + i))).asSep ⋆
      VerifyingKeyRegion (spVal + 408#32) pkB axW ayW azW atW ⋆
      (CryptoRegionV2.word (spVal + 808#32) 42 hasherW).asSep ⋆
      (CryptoRegionV2.byte (spVal + 744#32) 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ Eq r5 := by
    have hAll := carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2
      (carve_sep_chain2 hSStack hSVk) hSH) hSSig) hSRoL
    rw [wordRegionV2_split_at spCal calWords 80 stTotW (by decide)] at hAll
    exact hAll
  have hPkEq : (List.range 32).map pkB = bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk :=
    (bv256ToLEBytes_eq_map _).symm
  have hSigEq : (List.range 64).map sigB = bv512ToLEBytes hdr.signature :=
    (bv512ToLEBytes_eq_map _).symm
  have hTake32 := sig64_take32 sigB
  have hDrop32 := sig64_drop32 sigB
  have hChOw : PrehashedMmioConsistent hRun.stSigCall hRun.stSigRet payload
      (ed25519phDom2 1 [] ++ (List.range 32).map sigB ++ (List.range 32).map pkB ++
        sha512 payload) := by
    rw [hPkEq, ← hTake32, hSigEq]
    exact combohashPrehashedConsistent_to_prehashedMmio hCh
  have hVkDom := sp_vk_disj_dom hSpLo0 hVkTo
  let ow : OuterWrapperContracts env := { hLive := hLive, verifyRaw := vr }
  obtain ⟨hSLt, hSpec⟩ :=
    bao1xBoot0_verify_prehashed_sound env ow calWords ⟨by decide, hVrStack⟩
      hRun.stSigCall (Eq r5) spCal (spVal + 408#32) (spVal + 808#32) (spVal + 744#32)
      0x6000_b66a#32 stTotW (fun i => stTotW (calWords + i)) axW ayW azW atW hasherW pkB sigB
      payload P (fun _ _ => rfl) hNorm.2.2.1 (hSpSig.trans hSpEq) hA0 hA1 hA2 hNorm.2.2.2.1
      (by decide) hSpCalAl hSpCalSram (bv32_add_mod4 hSpAl (by decide) hVkTo) hVkNW hVkDom
      (bv32_add_mod4 hSpAl (by decide) hHTo) hHNW (bv32_add_mod4 hSpAl (by decide) hSigTo) hSigNW
      hBX hBY hBZ hBT hAX hAY hAZ hAT hLayF hMem
      hRun.nSig hRun.stSigRet (normalReturnSteps_to_firstReturnSteps hNorm)
      (fun k st' hB hPc' hSp' hRds => hFirstRet k st' hB hPc' (hSp'.trans hSpEq.symm) hRds)
      hChOw hRes0
  obtain ⟨hAV, _, _⟩ := edPointDecode_valid hDecA
  obtain ⟨R', hR'V, hEnc, hStraus⟩ := verifyRawRCalcSpec_implies_straus_bridge hPV hAV hPEqA hSLt
    hSpec
  rw [← hPkEq, ← hSigEq]
  refine ed25519_straus_implies_verify_prehashed ((List.range 32).map pkB)
    ((List.range 64).map sigB) [] payload A R' (by decide) (by simp) (by simp)
    (by rw [hPkEq]; exact hDecA) (by rw [hDrop32]; exact hSLt) hR'V
    (by rw [hTake32, hDrop32]; exact hStraus) (by rw [hTake32]; exact hEnc)

/-- **Obligation 3 of `sigCheckCallContract_mk_rfc8032` (`PC_VERIFY_STRICT` = `0x6001_3816`):**
Composes ZERO-ASSUMPTION `bao1xBoot0_internalSignature_tryFrom_correct`,
`bao1xBoot0_verify_strict_sound` (with ZERO-ASSUMPTION `decompress`, `is_small_order`,
`memcpy_unaligned_64_from1`, `memcmp`, and read-only `MsgPreservingFrame`), projective
equivalence, and `ed25519_straus_implies_verify_strict` — parameterized **ONLY** over trace-scoped
`VerifyRawContract`! -/
private theorem bao1xBoot0_rfc8032_obligation3_verifyStrict {env : MmioEnv 32}
    (vr : VerifyRawContract env) (hVrStack : vr.stackWords ≤ 3992)
    (hLive : CombohashDriver.CombohashDoneLiveness env)
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
    {dmem0 : Mem 32} {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet)
    (hSpSig : hRun.stSigCall.mach.data.regs.get .sp = spVal)
    (hMsgNoWrap : (hRun.stSigCall.mach.data.regs.get .a1).toNat +
      (hRun.stSigCall.mach.data.regs.get .a2).toNat < 2 ^ 32)
    (hFirstRet : ∀ k st',
      Boot0Steps env k hRun.stSigCall st' →
      st'.mach.pc = pc64 0x6000_b5c4#32 →
      st'.mach.data.regs.get .sp = spVal →
      (∃ pfx, st'.mmioLog = pfx ++ hRun.stSigCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
      FirstReturnSteps env k 0x6000_b5c4#32 hRun.stSigCall st') :
    ∀ (msg : List UInt8),
      msg.length < 2 ^ 32 →
      (128 ≤ msg.length - 64 →
        (hRun.stSigCall.mach.data.regs.get .a1 + 64#32).toNat % 4 = 0) →
      ValidLeafCallFrame hRun.stSigCall 0x6000_b5c4#32 LEAF_STACK_BYTES →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 408#32) 192 →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (hRun.stSigCall.mach.data.regs.get .a1)
        (hRun.stSigCall.mach.data.regs.get .a2).toNat →
      DisjointFromStack (hRun.stSigCall.mach.data.regs.get .sp) LEAF_STACK_BYTES
        (spVal + 744#32) 64 →
      NormalReturnSteps env hRun.nSig PC_VERIFY_STRICT 0x6000_b5c4#32
        hRun.stSigCall hRun.stSigRet →
      hRun.stSigCall.mach.data.regs.get .a0 = spVal + 408#32 →
      hRun.stSigCall.mach.data.regs.get .a3 = spVal + 744#32 →
      MemHasVerifyingKey hRun.stSigCall.mach.data.dmem
        (spVal + 408#32) (bao1xBoot0Pubkeys hRun.k).pk →
      memLoadSig64 hRun.stSigCall.mach.data.dmem (spVal + 744#32) hdr.signature →
      MemBytesAt hRun.stSigCall.mach.data.dmem (hRun.stSigCall.mach.data.regs.get .a1) msg →
      hRun.stSigCall.mach.data.regs.get .a2 = BitVec.ofNat 32 msg.length →
      CombohashStrictConsistent env hRun.nSig hRun.stSigCall hRun.stSigRet
        ((bv512ToLEBytes hdr.signature).take 32 ++
          bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk ++ msg) →
      hRun.stSigRet.mach.data.regs.get .a0 = 0#32 →
      ed25519VerifyStrictSpec (bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk)
        (bv512ToLEBytes hdr.signature) msg := by
  intro msg hMsgLen hRemAl hFrame _ hDMsg _ hNorm hA0 hA3 hVk hSig hMsgMem hA2 hCh hRes0
  rcases hFrame with ⟨hLay, hSram, hSpAlB, hSpLo, hSpHi, _⟩
  rw [hSpSig] at hSpAlB hSpLo hSpHi hDMsg
  have hSpAl : spVal.toNat % 4 = 0 := bv32_isAligned_w32_mod4 hSpAlB
  have hSpLo0 : SRAM_BASE.toNat ≤ spVal.toNat := Nat.le_trans (Nat.le_add_right _ _) hSpLo
  let calWords : Nat := 3992; let spCal : BitVec 32 := spVal - 16384#32
  obtain ⟨hSpCalTo, hSpEq, hSpCalSram, hSpCalNW, hSpCalAl, hSpLeVal⟩ :=
    bv32_sub_sram_setup (k := 16384) hSpLo hSpHi hSpAl (by decide)
  have hSpCalNW' : spCal.toNat + 16384 ≤ 2 ^ 32 := Nat.le_of_lt hSpCalNW
  have hVkTo : (spVal + 408#32).toNat = spVal.toNat + 408 := bv32_add_sram_off hSpHi (by decide)
  have hSigTo : (spVal + 744#32).toNat = spVal.toNat + 744 := bv32_add_sram_off hSpHi (by decide)
  have hVkNW : (spVal + 408#32).toNat + 192 < 2 ^ 32 := sram_off_nw hVkTo hSpHi (by decide)
  have hSigNW : (spVal + 744#32).toNat + 64 < 2 ^ 32 := sram_off_nw hSigTo hSpHi (by decide)
  let msgPtr := hRun.stSigCall.mach.data.regs.get .a1
  have hA2To : (hRun.stSigCall.mach.data.regs.get .a2).toNat = msg.length := by
    rw [hA2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMsgLen]
  rw [hA2To] at hDMsg hMsgNoWrap
  obtain ⟨stTotW, rStack, hSStack, hOutStack, _⟩ :=
    mem_carve_sram_words_from hRun.stSigCall.mach.data.dmem hRun.stSigCall.mach.data.dmem
      spCal (calWords + 104) hSram hSpCalSram (fun _ _ => rfl)
  have hVkAg : ∀ i < 192, rStack.get? (spVal + 408#32 + BitVec.ofNat 32 i) =
      hRun.stSigCall.mach.data.dmem.get? (spVal + 408#32 + BitVec.ofNat 32 i) := fun i hi =>
    hOutStack _ (disj_sp_le hSpCalNW' (Nat.le_of_lt hVkNW) (nat_le_of_eq_add hSpLeVal hVkTo) hi)
  obtain ⟨A, P, axW, ayW, azW, atW, r2, hDecA, hPV, hPEqA, hBX, hBY, hBZ, hBT,
    hAX, hAY, hAZ, hAT, hSVk, hOut2, _⟩ := memHasVerifyingKey_to_verifyingKeyRegion
      (Nat.le_of_lt hVkNW) (memHasVerifyingKey_of_agree hVkAg hVk)
  let sigB : Nat → UInt8 := fun i => UInt8.ofBitVec (hdr.signature.extractLsb' (8 * i) 8)
  obtain ⟨r3, hSSig, hOut3, _⟩ :=
    mem_carve_byte_from r2 (spVal + 744#32) 64 sigB (by decide) (fun i hi => by
      rw [hOut2 _ (disj_sp_le (Nat.le_of_lt hVkNW) (Nat.le_of_lt hSigNW)
            (by rw [hVkTo, hSigTo]; exact nat_off_le (by decide)) hi),
          hOutStack _ (disj_sp_le hSpCalNW' (Nat.le_of_lt hSigNW)
            (nat_le_of_eq_add hSpLeVal hSigTo) hi)]
      exact mem_loadInt1_get? (hSig i hi))
  obtain ⟨r7, hSRo4⟩ := mem_carve_rodata_4 hLay (r := r3) fun off len hFit i hi => by
    rw [hOut3 _ (disj_rom_sram (nat_le_of_eq_add hSpLo0 hSigTo) (Nat.le_of_lt hSigNW) hFit hi),
        hOut2 _ (disj_rom_sram (nat_le_of_eq_add hSpLo0 hVkTo) (Nat.le_of_lt hVkNW) hFit hi),
        hOutStack _ (disj_rom_sram hSpCalSram.1 hSpCalNW' hFit hi)]
  let pkB : Nat → UInt8 := fun i =>
    UInt8.ofBitVec ((bao1xBoot0Pubkeys hRun.k).pk.extractLsb' (8 * i) 8)
  have hChRest : (VerifyingKeyRegion (spVal + 408#32) pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte (spVal + 744#32) 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7) rStack :=
    chSep (carve_sep_chain2 (carve_sep_chain2 hSVk hSSig) hSRo4)
  have hRestUnique : ∀ m,
      (VerifyingKeyRegion (spVal + 408#32) pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte (spVal + 744#32) 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7) m →
      ∀ k : BitVec 32, 4 * (calWords + 104) ≤ (k - spCal).toNat →
        m.get? k = hRun.stSigCall.mach.data.dmem.get? k := by
    intro m hm k hk
    have hEqM : m = rStack := by
      unfold VerifyingKeyRegion at hm hChRest
      rw [extPointRegion_eq_pack40] at hm hChRest
      exact sep_det_pair (sep_det_pair (sep_det_pair (sep_det_pair (sep_det_pair (sep_det_pair
        (sep_det_pair (sep_det_eq _) (sep_det_eq _)) (sep_det_eq _)) (sep_det_eq _))
        (sep_det_eq _)) (sep_det_eq _)) (sep_det_eq _)) (sep_det_eq _) m rStack hm hChRest
    rw [hEqM]; exact hOutStack k hk
  have hLayF := layoutPreservingFrame_of_sep_eq hLay hSpCalSram hRestUnique
  have hMsgDisjSt : DisjointSpan spCal (4 * (calWords + 104)) msgPtr msg.length := by
    dsimp only [msgPtr]; rcases hDMsg with hLo | hHi
    · exact Or.inr (hSpCalTo.symm ▸ hLo)
    · exact Or.inl (Nat.le_trans hSpLeVal hHi)
  have hMsgF := msgPreservingFrame_of_sep_eq hMsgMem hSpCalSram (Nat.le_of_lt hMsgNoWrap)
    hMsgDisjSt hRestUnique
  have hMem : hRun.stSigCall.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords stTotW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104
        (fun i => stTotW (calWords + i))).asSep ⋆
      VerifyingKeyRegion (spVal + 408#32) pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte (spVal + 744#32) 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ Eq r7 := by
    have hAll := carve_sep_chain2 hSStack hChRest
    rw [wordRegionV2_split_at spCal calWords 104 stTotW (by decide)] at hAll
    exact chSep hAll
  have hPkEq : (List.range 32).map pkB = bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk :=
    (bv256ToLEBytes_eq_map _).symm
  have hSigEq : (List.range 64).map sigB = bv512ToLEBytes hdr.signature :=
    (bv512ToLEBytes_eq_map _).symm
  have hTake32 := sig64_take32 sigB
  have hDrop32 := sig64_drop32 sigB
  have hChOw : StrictMmioConsistent hRun.stSigCall hRun.stSigRet
      ((List.range 32).map sigB ++ (List.range 32).map pkB ++ msg) := by
    rw [hPkEq, ← hTake32, hSigEq]
    exact combohashStrictConsistent_to_strictMmio hCh
  have hVkDom := sp_vk_disj_dom hSpLo0 hVkTo
  let ow : OuterWrapperContracts env := { hLive := hLive, verifyRaw := vr }
  obtain ⟨hSLt, _, _, hNSR, hNSP, hDecImp, hSpec⟩ :=
    bao1xBoot0_verify_strict_sound env ow calWords ⟨by decide, hVrStack⟩
      hRun.stSigCall (Eq r7) spCal (spVal + 408#32) msgPtr (spVal + 744#32) 0x6000_b5c4#32
      stTotW (fun i => stTotW (calWords + i)) axW ayW azW atW pkB sigB msg P
      hNorm.2.2.1 (hSpSig.trans hSpEq) hA0 rfl hA2 hA3 hNorm.2.2.2.1 (by decide)
      hSpCalAl hSpCalSram (bv32_add_mod4 hSpAl (by decide) hVkTo) hVkNW hVkDom hMsgLen hMsgNoWrap
      hRemAl (bv32_add_mod4 hSpAl (by decide) hSigTo) hSigNW hBX hBY hBZ hBT hAX hAY hAZ hAT
      hLayF hMsgF hMem
      hRun.nSig hRun.stSigRet (normalReturnSteps_to_firstReturnSteps hNorm)
      (fun k st' hB hPc' hSp' hRds => hFirstRet k st' hB hPc' (hSp'.trans hSpEq.symm) hRds)
      hChOw hRes0
  obtain ⟨hAV, _, _⟩ := edPointDecode_valid hDecA
  have hNSA : ¬ edIsSmallOrder A := fun h => hNSP ((edIsSmallOrder_of_equiv hPV hAV hPEqA).mpr h)
  obtain ⟨R', hR'V, hEnc, hStraus⟩ := verifyRawRCalcSpec_implies_straus_bridge hPV hAV hPEqA hSLt
    hSpec
  have hYLt : leBytesToNat ((List.range 32).map sigB) % 2 ^ 255 < p25519 := by
    rw [← hEnc]; dsimp only [edPointEncode]; rw [leBytesToNat_natToLEBytes]
    have hyLt : feMul R'.Y (feInv R'.Z) < p25519 := feMul_lt _ _
    have hy255 : feMul R'.Y (feInv R'.Z) < 2 ^ 255 := Nat.lt_trans hyLt (by decide +kernel)
    have hx2 : feMul R'.X (feInv R'.Z) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h256 : 2 ^ (8 * 32) = 2 ^ 255 + 2 ^ 255 := by decide +kernel
    have hMod256 : (feMul R'.Y (feInv R'.Z) + feMul R'.X (feInv R'.Z) % 2 * 2 ^ 255) %
        2 ^ (8 * 32) = feMul R'.Y (feInv R'.Z) + feMul R'.X (feInv R'.Z) % 2 * 2 ^ 255 :=
      Nat.mod_eq_of_lt (h256.symm ▸ Nat.add_lt_add_of_lt_of_le hy255
        (Nat.le_trans (Nat.mul_le_mul_right _ hx2) (by rw [Nat.one_mul]; exact Nat.le_refl _)))
    rw [hMod256, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy255]
    exact hyLt
  rw [← hPkEq, ← hSigEq]
  refine ed25519_straus_implies_verify_strict ((List.range 32).map pkB)
    ((List.range 64).map sigB) msg A (dalekDecompressSpec sigB).2 R'
    (by simp) (by simp) (by rw [hPkEq]; exact hDecA)
    (by rw [hTake32]; exact hDecImp hYLt) hNSA hNSR
    (by rw [hDrop32]; exact hSLt) hR'V (by rw [hTake32, hDrop32]; simpa using hStraus)
    (by rw [hTake32]; exact hEnc)

/-- **RFC 8032 `SigCheckRunContract` Bridge Parameterized over `VerifyRawContract`
(`bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw`, `<= std3`):**
Composes all Phase-2B machine-code proofs into `SigCheckRunContract env rfc8032Ed25519phOracle hRun`
given `vr : VerifyRawContract env` (`vr.stackWords ≤ 3992`), `hLive : CombohashDoneLiveness env`,
caller SRAM frame `InSramSpan spVal 1352`, strict-arm `hMsgNoWrap`, and the 3 multi-call-safe
event-count/`sp`-scoped `FirstReturnSteps` premises (`hFromFirstRet` guarded by `hRun.disc ≠ 0#32`,
`hPhFirstRet` scoped by `pfx = [] ∨ (countOpt2Ifstart = 1 ∧ countDigestReads = 32)`, and
`hStFirstRet` scoped by `pfx = [] ∨ (countOpt2Ifstart = 1 ∧ countDigestReads = 16)` — strictly
separating Visit #1 from Visit #2 across paranoid recheck, `self_check 1 → 2`, `boot_order`
fallback, and the intra-`validate_image` 4-key loop via `validate_image`'s mandatory `OPT2 := 4`
reset at `0x6000_af70` / `0x6000_b1d4`; see `multiCall_countOpt2_separation`). *(Instantiated with
ZERO cryptographic assumptions in `Boot0Ed25519Finale` via
`bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`! A future Stage-2 `Boot0StepsInCrypto` upgrade
can eliminate these 3 premises altogether.)* -/
theorem bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw {env : MmioEnv 32}
    (vr : VerifyRawContract env) (hVrStack : vr.stackWords ≤ 3992)
    (hLive : CombohashDriver.CombohashDoneLiveness env)
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spVal sretPtr retPc : BitVec 32}
    {dmem0 : Mem 32} {st0 stRet : MmioState 32}
    (hRun : ValidateImageRun env cfg hdr spVal sretPtr retPc dmem0 st0 stRet)
    (hCallerFrame : InSramSpan spVal 1352)
    (hMsgNoWrap : hdr.aadLen ≠ 0#32 →
      (hRun.stSigCall.mach.data.regs.get .a1).toNat +
      (hRun.stSigCall.mach.data.regs.get .a2).toNat < 2 ^ 32)
    (hFromFirstRet : hRun.disc ≠ 0#32 → ∀ n st',
      Boot0Steps env n hRun.stFromCall st' →
      st'.mach.pc = pc64 0x6000_ad70#32 →
      st'.mmioLog = hRun.stFromCall.mmioLog →
      st'.mach.data.regs.get .sp = spVal →
      FirstReturnSteps env n 0x6000_ad70#32 hRun.stFromCall st')
    (hPhFirstRet : hdr.aadLen = 0#32 → ∀ k st',
      Boot0Steps env k hRun.stSigCall st' →
      st'.mach.pc = pc64 0x6000_b66a#32 →
      st'.mach.data.regs.get .sp = spVal →
      (∃ pfx, st'.mmioLog = pfx ++ hRun.stSigCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) →
      FirstReturnSteps env k 0x6000_b66a#32 hRun.stSigCall st')
    (hStFirstRet : hdr.aadLen ≠ 0#32 → ∀ k st',
      Boot0Steps env k hRun.stSigCall st' →
      st'.mach.pc = pc64 0x6000_b5c4#32 →
      st'.mach.data.regs.get .sp = spVal →
      (∃ pfx, st'.mmioLog = pfx ++ hRun.stSigCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
      FirstReturnSteps env k 0x6000_b5c4#32 hRun.stSigCall st') :
    SigCheckRunContract env rfc8032Ed25519phOracle hRun := by
  have hOutSram : InSramSpan (spVal + 1040#32) 164 :=
    inSramSpan_sub hCallerFrame (by decide)
  have hSpSig : hRun.stSigCall.mach.data.regs.get .sp = spVal := by
    rcases hRun.hSigBranch with
      ⟨_, _, _, _, hSp, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, hSp, _, _, _, _, _, _, _, _⟩ <;> exact hSp
  refine
    { fromBytes_ok :=
        bao1xBoot0_rfc8032_obligation1_decompress hRun hOutSram hFromFirstRet
      sigVerify_ok := fun _ hRes0 hArm => ?_ }
  rcases hArm with
    ⟨hAad0, payload, hPLen, hPMem, hHash, hFrame, hDvk, hDh, hDs, hNorm,
     hA0, hA1, hA2, hVk, hSig, hCh⟩ |
    ⟨hAadNz, hAadLe, payload, aad, hPLen, hPMem, hALen, hAMem, hMsg, hMLen,
     hFrame, hDvk, hDm, hDs, hNorm, hA0, hA3, hVk, hSig, hCh⟩
  · refine ⟨payload, hPLen, hPMem, ?_⟩
    simp only [hAad0, ↓reduceIte]
    exact bao1xBoot0_rfc8032_obligation2_verifyPrehashed vr
      (Nat.le_trans hVrStack (by decide)) hLive hRun hSpSig
      (hPhFirstRet hAad0) payload hFrame hDvk hDh hDs hNorm hA0 hA1 hA2 hVk hSig hHash hCh hRes0
  · refine ⟨payload, hPLen, hPMem, ?_⟩
    simp only [hAadNz, ↓reduceIte]
    have hShaLen : (sha256Digest (sha512 payload)).length = 32 := State.toBEBytes_length _
    have hMsgLenLt : (aad ++ sha256Digest (sha512 payload)).length < 2 ^ 32 := by
      rw [List.length_append, hShaLen]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (hALen.symm ▸ hAadLe) 32) (by decide)
    exact ⟨hAadLe, aad, hALen, hAMem,
      bao1xBoot0_rfc8032_obligation3_verifyStrict vr hVrStack hLive hRun hSpSig
        (hMsgNoWrap hAadNz) (hStFirstRet hAadNz) (aad ++ sha256Digest (sha512 payload))
        hMsgLenLt (by
          intro h; rw [List.length_append, hShaLen] at h
          have hle : aad.length + 32 - 64 ≤ 60 + 32 - 64 :=
            Nat.sub_le_sub_right (Nat.add_le_add_right (hALen.symm ▸ hAadLe) 32) 64
          exact absurd (Nat.le_trans h hle) (by decide))
        hFrame hDvk hDm hDs hNorm hA0 hA3 hVk hSig hMsg hMLen hCh hRes0⟩

end

/-! ## 5. Axiom Purity Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rfc8032_obligation1_decompress'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_rfc8032_obligation1_decompress

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
