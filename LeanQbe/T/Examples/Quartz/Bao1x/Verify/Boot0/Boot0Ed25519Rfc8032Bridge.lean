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
theorem normalReturnSteps_to_firstReturnSteps {env : MmioEnv 32} {n : Nat}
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

private theorem bv32_in_span_iff {a k : BitVec 32} {n : Nat}
    (hNW : a.toNat + n ≤ 2 ^ 32) :
    (k - a).toNat < n ↔ a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + n := by
  have hk := k.isLt; have ha := a.isLt
  rw [BitVec.toNat_sub]
  by_cases hle : a.toNat ≤ k.toNat
  · have hMod : (2 ^ 32 - a.toNat + k.toNat) % 2 ^ 32 = k.toNat - a.toNat := by
      have : 2 ^ 32 - a.toNat + k.toNat = 2 ^ 32 + (k.toNat - a.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hMod]; omega
  · have hMod : (2 ^ 32 - a.toNat + k.toNat) % 2 ^ 32 = 2 ^ 32 - a.toNat + k.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hMod]; omega

private theorem disjointSpan_sub_ge {a1 a2 : BitVec 32} {n1 n2 : Nat}
    (h1 : a1.toNat + n1 ≤ 2 ^ 32) (h2 : a2.toNat + n2 ≤ 2 ^ 32)
    (hDisj : DisjointSpan a1 n1 a2 n2) {i : Nat} (hi : i < n2) :
    n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat := by
  by_cases hGe : n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat
  · exact hGe
  · exfalso
    have hIn := (bv32_in_span_iff h1).mp (Nat.lt_of_not_ge hGe)
    have hAdd : (a2 + BitVec.ofNat 32 i).toNat = a2.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
    rw [hAdd] at hIn
    rcases hDisj with hL | hR <;> omega

private theorem extHashMap_not_mem_of_get?_none {m : Mem 32} {k : BitVec 32}
    (h : m.get? k = none) : k ∉ m := by
  intro hm
  rw [Std.ExtHashMap.get?_eq_getElem?] at h
  have hS : m[k]?.isSome = true := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm
  rw [h] at hS; cases hS

private theorem foldl_erase_get? (base : BitVec 32) :
    ∀ (n : Nat) (m : Mem 32), n ≤ 2 ^ 32 → ∀ (k : BitVec 32),
      ((List.range n).foldl (fun acc i => acc.erase (base + BitVec.ofNat 32 i)) m).get? k =
        if n ≤ (k - base).toNat then m.get? k else none
  | 0, m, _, k => by simp
  | n + 1, m, hLen, k => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase,
        ← Std.ExtHashMap.get?_eq_getElem?, foldl_erase_get? base n m (by omega) k]
    by_cases hEq : base + BitVec.ofNat 32 n = k
    · subst hEq
      have hSub : (base + BitVec.ofNat 32 n - base).toNat = n := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
      simp only [beq_self_eq_true, ↓reduceIte, hSub]
      exact (ite_eq_right (by omega)).symm
    · have hNe : (base + BitVec.ofNat 32 n == k) = false := beq_false_of_ne hEq
      have hSubNe : (k - base).toNat ≠ n := fun hS => by
        have h1 : BitVec.ofNat 32 (k - base).toNat = k - base :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt)
        apply hEq; rw [← hS, h1, BitVec.add_comm, BitVec.sub_add_cancel]
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      by_cases hLt : n ≤ (k - base).toNat
      · rw [ite_eq_left hLt, ite_eq_left (show n + 1 ≤ (k - base).toNat by omega)]
      · rw [ite_eq_right hLt, ite_eq_right (show ¬(n + 1 ≤ (k - base).toNat) by omega)]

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
    · rw [List.getElem?_eq_getElem hLt, ite_eq_right (by omega), Option.none_or]
      have hSelf : base + BitVec.ofNat 32 (k - base).toNat = k := by
        have hEq : BitVec.ofNat 32 (k - base).toNat = k - base :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt)
        rw [hEq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hG := hGet (k - base).toNat hLt
      rw [hSelf] at hG; exact hG.symm
    · have hGe : bs.length ≤ (k - base).toNat := by omega
      rw [List.getElem?_eq_none hGe, ite_eq_left hGe, Option.or_none]
  have hInter : (bs.At base).inter rest = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    by_cases hLt : (k - base).toNat < bs.length
    · exact extHashMap_not_mem_of_get?_none (by rw [hRestGet k, ite_eq_right (by omega)]) hk.2
    · exact extHashMap_not_mem_of_get?_none
        (by rw [Std.ExtHashMap.get?_eq_getElem?, get?_At bs base k hLen,
                List.getElem?_eq_none (by omega)]) hk.1
  refine ⟨rest, ?_, fun k hk => by rw [hRestGet k, ite_eq_left hk],
    fun k hk => by rw [hRestGet k, ite_eq_right (by omega)]⟩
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
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hNW : base.toNat + 4 * nWords < 2 ^ 32 := by have := hSpan.2; omega
  have hEx : ∀ i < 4 * nWords, ∃ b : UInt8, dmem.get? (base + BitVec.ofNat 32 i) = some b := by
    intro i hi; rw [hAgree i hi]
    have hAdd : (base + BitVec.ofNat 32 i).toNat = base.toNat + i :=
      bv32_add_ofNat_toNat_ow (by omega)
    exact hSram _ (by have := hSpan.1; omega) (by have := hSpan.2; omega)
  let bFn : Nat → UInt8 := fun i =>
    if hi : i < 4 * nWords then Classical.choose (hEx i hi) else 0
  let bs : List UInt8 := (List.range (4 * nWords)).map bFn
  have hLen : bs.length = 4 * nWords := by simp [bs]
  have hGet : ∀ i (hi : i < bs.length), dmem.get? (base + BitVec.ofNat 32 i) = some bs[i] := by
    intro i hi; have hi' : i < 4 * nWords := by omega
    simp only [bs, List.getElem_map, List.getElem_range, bFn, hi', ↓reduceDIte]
    exact Classical.choose_spec (hEx i hi')
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_at dmem base bs (by omega) hGet
  let w : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt bs (4 * j)
  rw [← wordRegionV2_bytesU32LEAt base nWords bs hLen] at hSep
  exact ⟨w, rest, hSep, fun k hk => hOut k (by omega), fun k hk => hIn k (by omega)⟩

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
      List.foldr_cons, List.foldr_nil] at h
    have h1 : b'.toBitVec.toNat = b'.toNat := rfl
    have h2 : b.toBitVec.toNat = b.toNat := rfl
    exact congrArg some (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by omega)))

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
          have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
          have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
          have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
          have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
          have hSum : v.toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 +
              b3.toNat * 16777216 := by omega
          intro j hj
          have hC : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hC with rfl | rfl | rfl | rfl
          · rw [h0]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b0.toNat = ((v >>> 0).setWidth 8).toNat
            rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, hSum]; omega
          · rw [h1]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b1.toNat = ((v >>> 8).setWidth 8).toNat
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hSum]
            omega
          · rw [h2]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b2.toNat = ((v >>> 16).setWidth 8).toNat
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hSum]
            omega
          · rw [h3]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b3.toNat = ((v >>> 24).setWidth 8).toNat
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hSum]
            omega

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
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hGet : ∀ i (hi : i < bs.length),
      dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) = some bs[i] := by
    intro i hi; have hi' : i < len := by omega
    rw [hAgree i hi', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hL := mem_loadInt1_get? (hLayout.2.1 (off + i) (by omega))
    simpa [bs, List.getElem_map, List.getElem_range] using hL
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_at dmem (BOOT0_START + BitVec.ofNat 32 off)
    bs (by omega) hGet
  have hRo : (CryptoRegionV2.rodata off len).asSep =
      Eq (bs.At (BOOT0_START + BitVec.ofNat 32 off)) := rfl
  rw [← hRo] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (by omega), fun k hk => hIn k (by omega)⟩

private theorem mem_carve_byte_from (dmem : Mem 32) (base : BitVec 32) (n : Nat)
    (f : Nat → UInt8) (hLen : n ≤ 2 ^ 32)
    (hGet : ∀ i < n, dmem.get? (base + BitVec.ofNat 32 i) = some (f i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.byte base n f).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, n ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < n → rest.get? k = none) := by
  let bs : List UInt8 := (List.range n).map f
  have hBLen : bs.length = n := by simp [bs]
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_at dmem base bs (by omega) (fun i hi => by
    have hi' : i < n := by omega
    simpa [bs, List.getElem_map, List.getElem_range] using hGet i hi')
  have hB : (CryptoRegionV2.byte base n f).asSep = Eq (bs.At base) := rfl
  rw [← hB] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (by omega), fun k hk => hIn k (by omega)⟩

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
    have hW := mem_loadU32_get? (hGet (idx / 4) (by omega)) (idx % 4) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (idx / 4) + idx % 4 = idx by omega] at hW
    exact hW
  obtain ⟨rest, hSep, hOut, hIn⟩ := mem_carve_byte_from dmem base (4 * nWords) f hLen hGetB
  have hEqW : (CryptoRegionV2.byte base (4 * nWords) f).asSep =
      (CryptoRegionV2.word base nWords w).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 base nWords w]
    exact byteRegionV2_congr base (4 * nWords) f (wordBytes w) (fun idx _ => by
      dsimp only [f, wordBytes]; rw [int_toBytes4_eq_u32]
      have hc : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
      rcases hc with h | h | h | h <;> simp [h])
  rw [hEqW] at hSep
  exact ⟨rest, hSep, hOut, hIn⟩

private theorem sep_unfold_union {a b d : Mem 32}
    (h : (Eq a ⋆ Eq b) d) : d = a.union b ∧ a.inter b = ∅ := by
  rw [LeanQbe.T.sep_iff] at h
  rcases h with ⟨a', b', hu, hi, rfl, rfl⟩
  exact ⟨hu.symm, hi⟩

private theorem sram_addr_disjoint_m0_m1 {a : BitVec 32}
    (hLo : SRAM_BASE.toNat ≤ a.toNat) (hHi : a.toNat < SRAM_TOP.toNat) :
    ¬ (boot0Aperture a = .m0 ∨ boot0Aperture a = .m1) := by
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hHi4 : a.extractLsb' 28 4 = 0x6#4 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat]
    change (a.toNat >>> 28) % 16 = 6; omega
  unfold boot0Aperture; rw [hHi4]; decide

private theorem sram_disjoint_boot0_rom {spCal : BitVec 32} {n : Nat}
    (hSpan : InSramSpan spCal n) :
    DisjointSpan spCal n BOOT0_START bao1xBoot0Size := by
  have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hS : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hSz : bao1xBoot0Size = 93296 := rfl
  exact Or.inr (by have := hSpan.1; omega)

private theorem loadInt_eq_of_get?_eq {m1 m2 : Mem 32} {a : BitVec 32} {n : Nat}
    (h : ∀ i < n, m1.get? (a + BitVec.ofNat 32 i) = m2.get? (a + BitVec.ofNat 32 i)) :
    Mem.loadInt m1 a n = Mem.loadInt m2 a n := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 2; apply List.map_congr_left
  intro i hi; exact h i (List.mem_range.mp hi)

private theorem word_toBytes_len (spCal : BitVec 32) (n : Nat) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word spCal n w).toBytes.length = 4 * n := by
  have h1 : ∀ l : List Nat,
      (l.flatMap (fun i => Int.toBytes 4 (w i).toInt)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ tl ih => simp [List.flatMap_cons, Int.toBytes_length, ih]; omega
  simpa [CryptoRegionV2.toBytes] using h1 (List.range n)

/-- **Zero-Assumption Proof of `LayoutPreservingFrame`:**
Whenever `dmem0` satisfies `Bao1xMmioMemLayout`, `[spCal, spCal + 4 * totalWords)` lies in SRAM,
and `rest` agrees with `dmem0` outside `[spCal, spCal + 4 * totalWords)`, ANY replacement of the
SRAM stack words preserves `Bao1xMmioMemLayout` automatically. -/
theorem layoutPreservingFrame_of_sram_carve {dmem0 rest : Mem 32} {spCal : BitVec 32}
    {totalWords : Nat}
    (hLay0 : Bao1xMmioMemLayout dmem0)
    (hSpan : InSramSpan spCal (4 * totalWords))
    (hOut : ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat → rest.get? k = dmem0.get? k) :
    LayoutPreservingFrame spCal totalWords (Eq rest) := by
  intro w d hSep
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hNW : spCal.toNat + 4 * totalWords ≤ 2 ^ 32 := by have := hSpan.2; omega
  let bs := (CryptoRegionV2.word spCal totalWords w).toBytes
  have hBsLen : bs.length = 4 * totalWords := word_toBytes_len spCal totalWords w
  have hSep' : (Eq (bs.At spCal) ⋆ Eq rest) d := hSep
  obtain ⟨hD, _⟩ := sep_unfold_union hSep'
  have hGetOut : ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      d.get? k = dmem0.get? k := fun k hk => by
    rw [hD, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, get?_At bs spCal k (by omega),
        ← Std.ExtHashMap.get?_eq_getElem?, List.getElem?_eq_none (by omega), Option.or_none]
    exact hOut k hk
  have hRomEq : ∀ off k, off + k ≤ bao1xBoot0Size →
      Mem.loadInt d (BOOT0_START + BitVec.ofNat 32 off) k =
      Mem.loadInt dmem0 (BOOT0_START + BitVec.ofNat 32 off) k := fun off k hFit =>
    loadInt_eq_of_get?_eq fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hGetOut _ (disjointSpan_sub_ge hNW (by
        have : BOOT0_START.toNat = 0x6000_0000 := by decide
        have : bao1xBoot0Size = 93296 := rfl; omega)
        (sram_disjoint_boot0_rom hSpan) (by omega))
  refine ⟨?_, fun off h => (hRomEq off 1 (by omega)).trans (hLay0.2.1 off h),
    fun off h => (hRomEq off 2 h).trans (hLay0.2.2.1 off h),
    fun off h => (hRomEq off 4 h).trans (hLay0.2.2.2 off h)⟩
  intro addr hAp wBytes hw
  have hBase : 4 * totalWords ≤ (addr - spCal).toNat := by
    by_cases hGe : 4 * totalWords ≤ (addr - spCal).toNat
    · exact hGe
    · exfalso
      have hIn := (bv32_in_span_iff hNW).mp (Nat.lt_of_not_ge hGe)
      exact sram_addr_disjoint_m0_m1 (by have := hSpan.1; omega) (by have := hSpan.2; omega) hAp
  have hNone0 : dmem0.get? addr = none := by
    have hL1 := hLay0.1 addr hAp 1 (by decide)
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hL1
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hL1
    cases hG : dmem0.get? addr with
    | none => rfl
    | some _ => rw [hG] at hL1; simp at hL1
  have hNone : d.get? addr = none := (hGetOut addr hBase).trans hNone0
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases wBytes with
  | zero => omega
  | succ m =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, BitVec.add_zero, List.mapM_cons, id_eq, hNone, Option.bind_eq_bind]
    rfl

/-- Lift `LayoutPreservingFrame` across any equivalent singleton frame predicate `F`. -/
theorem layoutPreservingFrame_of_sep_eq {dmem0 : Mem 32} {spCal : BitVec 32} {totalWords : Nat}
    {F : Mem 32 → Prop}
    (hLay0 : Bao1xMmioMemLayout dmem0)
    (hSpan : InSramSpan spCal (4 * totalWords))
    (hUnique : ∀ m, F m → ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      m.get? k = dmem0.get? k) :
    LayoutPreservingFrame spCal totalWords F := by
  intro w d hSep
  rw [LeanQbe.T.sep_iff] at hSep
  rcases hSep with ⟨a, b, hu, hi, ha, hb⟩
  apply layoutPreservingFrame_of_sram_carve hLay0 hSpan (hUnique b hb) w d
  rw [LeanQbe.T.sep_iff]
  exact ⟨a, b, hu, hi, ha, rfl⟩

/-- **Zero-Assumption Proof of Read-Only `MsgPreservingFrame` (Audit R92 `P1-8(b)`):**
Whenever `[msgPtr, msgPtr + msg.length)` is disjoint from the SRAM stack
`[spCal, spCal + 4 * totalWords)`, ANY stack replacement preserves `MemReadsBytes d msgPtr msg` —
even when `msgPtr` overlaps read-only `vkPtr`, `sigPtr`, or `.rodata`. -/
theorem msgPreservingFrame_of_sram_carve {dmem0 rest : Mem 32} {spCal msgPtr : BitVec 32}
    {totalWords : Nat} {msg : List UInt8}
    (hMsg0 : MemReadsBytes dmem0 msgPtr msg)
    (hSpan : InSramSpan spCal (4 * totalWords))
    (hMsgNW : msgPtr.toNat + msg.length ≤ 2 ^ 32)
    (hDisj : DisjointSpan spCal (4 * totalWords) msgPtr msg.length)
    (hOut : ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat → rest.get? k = dmem0.get? k) :
    MsgPreservingFrame spCal totalWords msgPtr msg (Eq rest) := by
  intro w d hSep i hi
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hNW : spCal.toNat + 4 * totalWords ≤ 2 ^ 32 := by have := hSpan.2; omega
  let bs := (CryptoRegionV2.word spCal totalWords w).toBytes
  have hBsLen : bs.length = 4 * totalWords := word_toBytes_len spCal totalWords w
  have hSep' : (Eq (bs.At spCal) ⋆ Eq rest) d := hSep
  obtain ⟨hD, _⟩ := sep_unfold_union hSep'
  rw [loadInt_eq_of_get?_eq (m1 := d) (m2 := dmem0) fun j hj => by
    have hJ0 : j = 0 := by omega
    subst hJ0; rw [BitVec.add_zero]
    rw [hD, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, get?_At bs spCal _ (by omega),
        ← Std.ExtHashMap.get?_eq_getElem?]
    have hGe := disjointSpan_sub_ge hNW hMsgNW hDisj hi
    rw [List.getElem?_eq_none (by omega), Option.or_none]
    exact hOut _ hGe]
  exact hMsg0 i hi

/-- Lift `MsgPreservingFrame` across any equivalent singleton frame predicate `F`. -/
theorem msgPreservingFrame_of_sep_eq {dmem0 : Mem 32} {spCal msgPtr : BitVec 32}
    {totalWords : Nat} {msg : List UInt8} {F : Mem 32 → Prop}
    (hMsg0 : MemReadsBytes dmem0 msgPtr msg)
    (hSpan : InSramSpan spCal (4 * totalWords))
    (hMsgNW : msgPtr.toNat + msg.length ≤ 2 ^ 32)
    (hDisj : DisjointSpan spCal (4 * totalWords) msgPtr msg.length)
    (hUnique : ∀ m, F m → ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      m.get? k = dmem0.get? k) :
    MsgPreservingFrame spCal totalWords msgPtr msg F := by
  intro w d hSep
  rw [LeanQbe.T.sep_iff] at hSep
  rcases hSep with ⟨a, b, hu, hi, ha, hb⟩
  apply msgPreservingFrame_of_sram_carve hMsg0 hSpan hMsgNW hDisj (hUnique b hb) w d
  rw [LeanQbe.T.sep_iff]
  exact ⟨a, b, hu, hi, ha, rfl⟩

private theorem sep_det_pair {A B : Mem 32 → Prop}
    (hA : ∀ x y, A x → A y → x = y) (hB : ∀ x y, B x → B y → x = y) :
    ∀ x y, (A ⋆ B) x → (A ⋆ B) y → x = y := by
  intro x y hx hy
  rw [LeanQbe.T.sep_iff] at hx hy
  rcases hx with ⟨x1, x2, hux, _, hAx, hBx⟩
  rcases hy with ⟨y1, y2, huy, _, hAy, hBy⟩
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
  have hSp1 := wordRegionV2_split_at base i (nWords - i) w (by omega)
  rw [show i + (nWords - i) = nWords by omega] at hSp1
  have hSp2 := wordRegionV2_split_at (base + BitVec.ofNat 32 (4 * i)) 1 (nWords - i - 1)
    (fun j => w (i + j)) (by omega)
  rw [show 1 + (nWords - i - 1) = nWords - i by omega] at hSp2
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
    simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
    have hb : ∀ k, (UInt8.ofBitVec ((w i >>> k).setWidth 8)).toNat = ((w i).toNat / 2 ^ k) % 256 :=
      fun k => by
        change ((w i >>> k).setWidth 8).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt := (w i).isLt
    have h0 := hb 0; have h8 := hb 8; have h16 := hb 16; have h24 := hb 24
    simp only [Nat.pow_zero, Nat.div_one, BitVec.ushiftRight_zero] at h0
    omega
  exact congrArg some hB

/-- Bridge from `ExtPointRegion` (`Boot0Ed25519CurveBase`) with `< 2 ^ 26` limbs to
`MemHasExtPoint160` (`Boot0Ed25519Spec`). -/
theorem memHasExtPoint160_of_extPointRegion {dmem : Mem 32} {ptr : BitVec 32}
    {xW yW zW tW : Nat → BitVec 32} {frame : Mem 32 → Prop} {P A : ExtPoint}
    (hMem : (ExtPointRegion ptr xW yW zW tW ⋆ frame) dmem)
    (hPValid : P.Valid) (hPEq : P.Equiv A)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW)
    (hBZ : Fe2625Bnd (2 ^ 26) zW) (hBT : Fe2625Bnd (2 ^ 26) tW)
    (hX : feVal xW % p25519 = P.X % p25519) (hY : feVal yW % p25519 = P.Y % p25519)
    (hZ : feVal zW % p25519 = P.Z % p25519) (hT : feVal tW % p25519 = P.T % p25519) :
    MemHasExtPoint160 dmem ptr A := by
  unfold ExtPointRegion at hMem
  have hMX : ((CryptoRegionV2.word ptr 10 xW).asSep ⋆
      ((CryptoRegionV2.word (ptr + 40#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (ptr + 80#32) 10 zW).asSep ⋆
       (CryptoRegionV2.word (ptr + 120#32) 10 tW).asSep ⋆ frame)) dmem := chSep hMem
  have hMY : ((CryptoRegionV2.word (ptr + 40#32) 10 yW).asSep ⋆
      ((CryptoRegionV2.word ptr 10 xW).asSep ⋆
       (CryptoRegionV2.word (ptr + 80#32) 10 zW).asSep ⋆
       (CryptoRegionV2.word (ptr + 120#32) 10 tW).asSep ⋆ frame)) dmem := chSep hMem
  have hMZ : ((CryptoRegionV2.word (ptr + 80#32) 10 zW).asSep ⋆
      ((CryptoRegionV2.word ptr 10 xW).asSep ⋆
       (CryptoRegionV2.word (ptr + 40#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (ptr + 120#32) 10 tW).asSep ⋆ frame)) dmem := chSep hMem
  have hMT : ((CryptoRegionV2.word (ptr + 120#32) 10 tW).asSep ⋆
      ((CryptoRegionV2.word ptr 10 xW).asSep ⋆
       (CryptoRegionV2.word (ptr + 40#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (ptr + 80#32) 10 zW).asSep ⋆ frame)) dmem := chSep hMem
  exact ⟨P, hPValid.1, hPValid.2, hPEq,
    ⟨fun i => xW i.val, fun i => memLoadU32_of_wordRegionV2 (by decide) hMX i.val i.isLt,
      fun i => hBX i.val i.isLt, hX⟩,
    ⟨fun i => yW i.val, fun i => memLoadU32_of_wordRegionV2 (by decide) hMY i.val i.isLt,
      fun i => hBY i.val i.isLt, hY⟩,
    ⟨fun i => zW i.val, fun i => memLoadU32_of_wordRegionV2 (by decide) hMZ i.val i.isLt,
      fun i => hBZ i.val i.isLt, hZ⟩,
    ⟨fun i => tW i.val, fun i => memLoadU32_of_wordRegionV2 (by decide) hMT i.val i.isLt,
      fun i => hBT i.val i.isLt, hT⟩⟩

private theorem natToLEBytes_getElem_aux :
    ∀ (len n j : Nat) (hj : j < len),
      (natToLEBytes len n)[j]'(by rw [natToLEBytes_length]; exact hj) =
        UInt8.ofNat ((n / 2 ^ (8 * j)) % 256)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, n, 0, _ => by simp [natToLEBytes]
  | m + 1, n, k + 1, hj => by
    simp only [natToLEBytes, List.getElem_cons_succ]
    rw [natToLEBytes_getElem_aux m (n / 256) k (by omega), Nat.div_div_eq_div_mul,
        show 256 * 2 ^ (8 * k) = 2 ^ (8 * (k + 1)) by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega]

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
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hAg (off + j) (by omega)]
    exact hl
  have hFe : ∀ (baseOff : Nat) (limbs : Fin 10 → BitVec 32), baseOff + 40 ≤ 192 →
      (∀ i : Fin 10, memLoadU32 m1 (vkPtr + BitVec.ofNat 32 baseOff +
        BitVec.ofNat 32 (4 * i.val)) (limbs i)) →
      (∀ i : Fin 10, memLoadU32 m2 (vkPtr + BitVec.ofNat 32 baseOff +
        BitVec.ofNat 32 (4 * i.val)) (limbs i)) := fun baseOff limbs hFit hL i => by
    have h := hU (baseOff + 4 * i.val) (by omega) (limbs i) (by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact hL i)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  refine ⟨fun i hi => by
    unfold memLoadU8; rw [loadInt_eq_of_get?_eq (m1 := m2) (m2 := m1) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hAg (i + j) (by omega)]
    exact hPk i hi, A, hDecA, P, hOnC, hZNe, hEqA,
    ⟨lx, hFe 32 lx (by decide) hlx, hbx, hvx⟩,
    ⟨ly, fun i => by
      have h := hFe 72 ly (by decide) (fun j => by
        rw [show vkPtr + BitVec.ofNat 32 72 = vkPtr + 32#32 + 40#32 by rw [BitVec.add_assoc]; rfl]
        exact hly j) i
      rwa [show vkPtr + BitVec.ofNat 32 72 = vkPtr + 32#32 + 40#32 by
        rw [BitVec.add_assoc]; rfl] at h, hby, hvy⟩,
    ⟨lz, fun i => by
      have h := hFe 112 lz (by decide) (fun j => by
        rw [show vkPtr + BitVec.ofNat 32 112 = vkPtr + 32#32 + 80#32 by rw [BitVec.add_assoc]; rfl]
        exact hlz j) i
      rwa [show vkPtr + BitVec.ofNat 32 112 = vkPtr + 32#32 + 80#32 by
        rw [BitVec.add_assoc]; rfl] at h, hbz, hvz⟩,
    ⟨lt, fun i => by
      have h := hFe 152 lt (by decide) (fun j => by
        rw [show vkPtr + BitVec.ofNat 32 152 = vkPtr + 32#32 + 120#32 by
          rw [BitVec.add_assoc]; rfl]
        exact hlt j) i
      rwa [show vkPtr + BitVec.ofNat 32 152 = vkPtr + 32#32 + 120#32 by
        rw [BitVec.add_assoc]; rfl] at h, hbt, hvt⟩⟩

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
  exact sep_ac (by ac_rfl) h12

/-- **Zero-Assumption Bridge `MemHasVerifyingKey` → `VerifyingKeyRegion` (`192` B):**
Carves the `192`-byte `VerifyingKeyRegion` (`32` B compressed `pk` + `160` B `EdwardsPoint` `P`
with all 40 limbs `< 2 ^ 26`) out of any memory satisfying `MemHasVerifyingKey dmem vkPtr pk`. -/
theorem memHasVerifyingKey_to_verifyingKeyRegion {dmem : Mem 32} {vkPtr : BitVec 32}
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
  have hBX : Fe2625Bnd (2 ^ 26) axW := fun i hi => by
    simp only [axW, hi, ↓reduceDIte]; exact hbx ⟨i, hi⟩
  have hBY : Fe2625Bnd (2 ^ 26) ayW := fun i hi => by
    simp only [ayW, hi, ↓reduceDIte]; exact hby ⟨i, hi⟩
  have hBZ : Fe2625Bnd (2 ^ 26) azW := fun i hi => by
    simp only [azW, hi, ↓reduceDIte]; exact hbz ⟨i, hi⟩
  have hBT : Fe2625Bnd (2 ^ 26) atW := fun i hi => by
    simp only [atW, hi, ↓reduceDIte]; exact hbt ⟨i, hi⟩
  have hPackLoad : ∀ i < 40, memLoadU32 dmem
      (vkPtr + 32#32 + BitVec.ofNat 32 (4 * i)) (extPack40 axW ayW azW atW i) := by
    intro i hi; unfold extPack40
    by_cases h10 : i < 10
    · simp only [h10, ↓reduceIte, axW, ↓reduceDIte]; exact hlx ⟨i, h10⟩
    · by_cases h20 : i < 20
      · simp only [h10, h20, ↓reduceIte, ayW, show i - 10 < 10 by omega, ↓reduceDIte]
        have h := hly ⟨i - 10, by omega⟩
        rwa [BitVec.add_assoc (vkPtr + 32#32),
             show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
             ← BitVec.ofNat_add, show 40 + 4 * (i - 10) = 4 * i by omega] at h
      · by_cases h30 : i < 30
        · simp only [h10, h20, h30, ↓reduceIte, azW, show i - 20 < 10 by omega, ↓reduceDIte]
          have h := hlz ⟨i - 20, by omega⟩
          rwa [BitVec.add_assoc (vkPtr + 32#32),
               show (80#32 : BitVec 32) = BitVec.ofNat 32 80 from rfl,
               ← BitVec.ofNat_add, show 80 + 4 * (i - 20) = 4 * i by omega] at h
        · simp only [h10, h20, h30, ↓reduceIte, atW, show i - 30 < 10 by omega, ↓reduceDIte]
          have h := hlt ⟨i - 30, by omega⟩
          rwa [BitVec.add_assoc (vkPtr + 32#32),
               show (120#32 : BitVec 32) = BitVec.ofNat 32 120 from rfl,
               ← BitVec.ofNat_add, show 120 + 4 * (i - 30) = 4 * i by omega] at h
  have hPkGet : ∀ i < 32, dmem.get? (vkPtr + BitVec.ofNat 32 i) = some (pkB i) := fun i hi =>
    mem_loadInt1_get? (hPk i hi)
  obtain ⟨r1, hSep1, hOut1, hIn1⟩ := mem_carve_byte_from dmem vkPtr 32 pkB (by decide) hPkGet
  have hVk32To : (vkPtr + 32#32).toNat = vkPtr.toNat + 32 := bv32_add_ofNat_toNat_ow (by omega)
  have hPackR1 : ∀ i < 40, memLoadU32 r1
      (vkPtr + 32#32 + BitVec.ofNat 32 (4 * i)) (extPack40 axW ayW azW atW i) := fun i hi => by
    have hL := hPackLoad i hi
    unfold memLoadU32 at hL ⊢
    rw [loadInt_eq_of_get?_eq (m1 := r1) (m2 := dmem) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hOut1 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega))
        (show 4 * i + j < 160 by omega))]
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
        have hIn := (bv32_in_span_iff (a := vkPtr + 32#32) (n := 160) (by omega)).mp
          (Nat.lt_of_not_ge hGe)
        have hIn192 := (bv32_in_span_iff (a := vkPtr) (k := k) hVkNW).mpr ⟨by omega, by omega⟩
        omega
    exact (hOut2 k h160).trans (hOut1 k (by omega))
  · intro k hk
    have hIn := (bv32_in_span_iff hVkNW).mp hk
    by_cases h32 : (k - vkPtr).toNat < 32
    · have hIn32 := (bv32_in_span_iff (a := vkPtr) (n := 32) (by omega)).mp h32
      have h160 : 160 ≤ (k - (vkPtr + 32#32)).toNat := by
        by_cases hGe : 160 ≤ (k - (vkPtr + 32#32)).toNat
        · exact hGe
        · exfalso
          have hIn2 := (bv32_in_span_iff (a := vkPtr + 32#32) (n := 160) (by omega)).mp
            (Nat.lt_of_not_ge hGe)
          omega
      exact (hOut2 k h160).trans (hIn1 k h32)
    · have hNotIn32 : ¬ (vkPtr.toNat ≤ k.toNat ∧ k.toNat < vkPtr.toNat + 32) :=
        fun h => h32 ((bv32_in_span_iff (a := vkPtr) (n := 32) (by omega)).mpr h)
      have hLt160 : (k - (vkPtr + 32#32)).toNat < 160 :=
        (bv32_in_span_iff (a := vkPtr + 32#32) (n := 160) (by omega)).mpr ⟨by omega, by omega⟩
      exact hIn2 k hLt160

/-- Projective invariance of `edIsSmallOrder`. -/
theorem edIsSmallOrder_of_equiv {P A : ExtPoint}
    (hPV : P.Valid) (hAV : A.Valid) (hEq : P.Equiv A) :
    edIsSmallOrder P ↔ edIsSmallOrder A := by
  have h8 := edPointMul8_congr hPV hAV hEq
  exact ⟨fun hS => extPointEquiv_trans (edPointMul8_valid hPV) (extPointEquiv_symm h8) hS,
    fun hS => extPointEquiv_trans (edPointMul8_valid hAV) h8 hS⟩

/-- Projective invariance of `VerifyRawRCalcSpec`. -/
theorem verifyRawRCalcSpec_of_equiv {prehashed : Bool}
    {pkL rL sL msg rCalc : List UInt8} {P A : ExtPoint}
    (hPV : P.Valid) (hAV : A.Valid) (hEq : P.Equiv A)
    (hSpec : VerifyRawRCalcSpec prehashed pkL rL sL msg P rCalc) :
    VerifyRawRCalcSpec prehashed pkL rL sL msg A rCalc := by
  rcases hSpec with ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, hEnc⟩
  refine ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, ?_⟩
  have hTailH : ∀ j, i0 < j → j < 256 → i8Val (hNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).1]; rfl
  have hTailS : ∀ j, i0 < j → j < 256 → i8Val (sNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).2]; rfl
  have hNegPV := edPointNeg_valid hPV; have hNegAV := edPointNeg_valid hAV
  obtain ⟨hPP, hPEq1, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegPV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  obtain ⟨hPA, hAEq1, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegAV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  have hZMulEq : (edZMul (nafSum hNaf) (edPointNeg P)).Equiv
      (edZMul (nafSum hNaf) (edPointNeg A)) := by
    rw [hSumH]; exact edNMul_congr hNegPV hNegAV (edPointNeg_congr hPV hAV hEq) _
  have hZMulPV : (edZMul (nafSum hNaf) (edPointNeg P)).Valid := by
    rw [hSumH]; exact edNMul_valid hNegPV _
  have hZMulAV : (edZMul (nafSum hNaf) (edPointNeg A)).Valid := by
    rw [hSumH]; exact edNMul_valid hNegAV _
  have hZMulBV : (edZMul (nafSum sNaf) edPointBase).Valid := by
    rw [hSumS]; exact edNMul_valid edPointBase_valid _
  have hAddEq := edPointAdd_congr hZMulPV hZMulAV hZMulBV hZMulBV hZMulEq (extPointEquiv_refl _)
  have hProjEq := extPointEquiv_trans (edPointAdd_valid hZMulAV hZMulBV)
    (extPointEquiv_trans (edPointAdd_valid hZMulPV hZMulBV) hPEq1 hAddEq)
    (extPointEquiv_symm hAEq1)
  rw [hEnc, edPointEncode_congr hPP hPA hProjEq]

private theorem verifyRawRCalcSpec_implies_straus_bridge
    {prehashed : Bool} {pkBytes rBytes sBytes msg : List UInt8} {P A : ExtPoint}
    (hPV : P.Valid) (hAV : A.Valid) (hPEq : P.Equiv A)
    (hSLt : leBytesToNat sBytes < edL)
    (hSpec : VerifyRawRCalcSpec prehashed pkBytes rBytes sBytes msg P rBytes) :
    let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
    let S := leBytesToNat sBytes
    let h := leBytesToNat (sha512 (domPrefix ++ rBytes ++ pkBytes ++ msg)) % edL
    ∃ R' : ExtPoint,
      R'.Valid ∧
      edPointEncode R' = rBytes ∧
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) := by
  intro domPrefix S h
  have hSpecA := verifyRawRCalcSpec_of_equiv hPV hAV hPEq hSpec
  rcases hSpecA with ⟨hNaf, sNaf, i0, hI0, hDh, hSumH, hDs, hSumS, hTails, hEnc⟩
  have hNegAV := edPointNeg_valid hAV
  have hTailH : ∀ j, i0 < j → j < 256 → i8Val (hNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).1]; rfl
  have hTailS : ∀ j, i0 < j → j < 256 → i8Val (sNaf j) = 0 := fun j hj1 hj2 => by
    rw [(hTails j hj1 hj2).2]; rfl
  obtain ⟨hPV', hPEqT, _⟩ := edPointEncode_projAsExt_straus_eq_edZMul hNegAV edPointBase_valid
    hDh hDs hI0 hTailH hTailS
  let R' := projAsExt (strausLoopSpec hNaf sNaf (edPointNeg A) edPointBase i0 edPointNeutral)
  have hS256 : S < 2 ^ 256 := Nat.lt_trans hSLt (by decide +kernel)
  have hH256 : h < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ edL_pos) (by decide +kernel)
  have hZ1 : edZMul (nafSum hNaf) (edPointNeg A) = edNMul h (edPointNeg A) := by rw [hSumH]; rfl
  have hZ2 : edZMul (nafSum sNaf) edPointBase = edNMul S edPointBase := by rw [hSumS]; rfl
  rw [hZ1, hZ2] at hPEqT
  have hAddComm : (edPointAdd (edNMul h (edPointNeg A)) (edNMul S edPointBase)).Equiv
      (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))) :=
    extPointEquiv_trans (edPointAdd_valid (edNMul_valid edPointBase_valid S)
        (edNMul_valid hNegAV h))
      (edPointAdd_comm _ _)
      (edPointAdd_congr (edNMul_valid edPointBase_valid S)
        (edScalarmult_valid edPointBase_valid S)
        (edNMul_valid hNegAV h) (edScalarmult_valid hNegAV h)
        (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hS256))
        (extPointEquiv_symm (edScalarmult_equiv_edNMul hNegAV hH256)))
  exact ⟨R', hPV', hEnc.symm,
    extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid hNegAV h) (edNMul_valid edPointBase_valid S))
      hPEqT hAddComm⟩

/-! ## 3. Obligation 1 (`PC_VERIFYING_KEY_NEW` = `0x6001_1232`) — Zero-Assumption Decompress -/

/-- **ZERO-ASSUMPTION Machine-Code Execution of Obligation 1 (`PC_VERIFYING_KEY_NEW`):**
For ANY burned-in key slot `k : Fin 4` and ANY valid M-mode call state at `PC_VERIFYING_KEY_NEW`
with `ValidLeafCallFrame` + `InSramSpan (spVal + 1040#32) 164` + `memLoadPk32`, directly executes
`bao1xBoot0_decompress_correct` (`391` insns, `36` callees, zero MMIO) and proves `tag = 1#32`,
`rfc8032Ed25519phOracle.validPubkey`, and full `MemHasExtPoint160` (all 40 limbs `< 2 ^ 26`)! -/
theorem bao1xBoot0_rfc8032_obligation1_decompress_exec (env : MmioEnv 32)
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
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hBaseSram : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTopSram : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hLeaf : LEAF_STACK_BYTES = 16384 := rfl
  let spBase : BitVec 32 := spVal - 2448#32
  have hSpBaseTo : spBase.toNat = spVal.toNat - 2448 := by
    dsimp only [spBase]; rw [BitVec.toNat_sub]
    have h1 : 2 ^ 32 - (2448#32 : BitVec 32).toNat + spVal.toNat =
        2 ^ 32 + (spVal.toNat - 2448) := by
      have : (2448#32 : BitVec 32).toNat = 2448 := rfl; omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSpEq : spVal = spBase + 2448#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSpBaseTo, show (2448#32 : BitVec 32).toNat = 2448 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hSpBaseSram : InSramSpan spBase 2448 := ⟨by omega, by omega⟩
  have hOutTo : (spVal + 1040#32).toNat = spVal.toNat + 1040 :=
    bv32_add_ofNat_toNat_ow (by omega)
  have hPkTo : (spVal + 1320#32).toNat = spVal.toNat + 1320 :=
    bv32_add_ofNat_toNat_ow (by omega)
  let pkB : Nat → UInt8 := fun i =>
    UInt8.ofBitVec ((bao1xBoot0Pubkeys k).pk.extractLsb' (8 * i) 8)
  obtain ⟨stackW, r1, hS1, hOut1, _⟩ :=
    mem_carve_sram_words_from stFromCall.mach.data.dmem stFromCall.mach.data.dmem
      spBase 612 hSram hSpBaseSram (fun _ _ => rfl)
  obtain ⟨outW, r2, hS2, hOut2, _⟩ :=
    mem_carve_sram_words_from stFromCall.mach.data.dmem r1 (spVal + 1040#32) 41 hSram hOutSram
      (fun i hi => hOut1 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi))
  obtain ⟨r3, hS3, hOut3, _⟩ :=
    mem_carve_byte_from r2 (spVal + 1320#32) 32 pkB (by decide) (fun i hi => by
      rw [hOut2 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi),
          hOut1 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi)]
      exact mem_loadInt1_get? (hPk i hi))
  have hRomDisj : ∀ off len, off + len ≤ bao1xBoot0Size →
      ∀ i < len, r3.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
        stFromCall.mach.data.dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) :=
    fun off len hFit i hi => by
      have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
      have hSz : bao1xBoot0Size = 93296 := rfl
      have hOffTo : (BOOT0_START + BitVec.ofNat 32 off).toNat = 0x6000_0000 + off :=
        bv32_add_ofNat_toNat_ow (by omega)
      rw [hOut3 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi),
          hOut2 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi),
          hOut1 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi)]
  obtain ⟨r4, hS4, hOut4, _⟩ :=
    mem_carve_rodata stFromCall.mach.data.dmem r3 RODATA_FE2625_ONE_OFF 40 hLay (by decide)
      (hRomDisj _ _ (by decide))
  obtain ⟨r5, hS5, hOut5, _⟩ :=
    mem_carve_rodata stFromCall.mach.data.dmem r4 RODATA_EDWARDS_D_OFF 40 hLay (by decide)
      (fun i hi => by
        have h1 : (BOOT0_START + BitVec.ofNat 32 RODATA_FE2625_ONE_OFF).toNat = 0x6001_6830 := by
          decide
        have h2 : (BOOT0_START + BitVec.ofNat 32 RODATA_EDWARDS_D_OFF).toNat = 0x6001_6920 := by
          decide
        rw [hOut4 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi)]
        exact hRomDisj _ _ (by decide) i hi)
  obtain ⟨r6, hS6, _, _⟩ :=
    mem_carve_rodata stFromCall.mach.data.dmem r5 RODATA_SQRT_M1_OFF 40 hLay (by decide)
      (fun i hi => by
        have h1 : (BOOT0_START + BitVec.ofNat 32 RODATA_FE2625_ONE_OFF).toNat = 0x6001_6830 := by
          decide
        have h2 : (BOOT0_START + BitVec.ofNat 32 RODATA_EDWARDS_D_OFF).toNat = 0x6001_6920 := by
          decide
        have h3 : (BOOT0_START + BitVec.ofNat 32 RODATA_SQRT_M1_OFF).toNat = 0x6001_6948 := by
          decide
        rw [hOut5 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi),
            hOut4 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi)]
        exact hRomDisj _ _ (by decide) i hi)
  have hOutSplit : (CryptoRegionV2.word (spVal + 1040#32) 41 outW).asSep =
      (CryptoRegionV2.word (spVal + 1040#32) 1 outW).asSep ⋆
      ExtPointRegion (spVal + 1040#32 + 4#32)
        (fun i => outW (1 + i)) (fun i => outW (11 + i))
        (fun i => outW (21 + i)) (fun i => outW (31 + i)) := by
    rw [wordRegionV2_split_at (spVal + 1040#32) 1 40 outW (by decide),
        show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl, extPointRegion_eq_pack40]
    exact congrArg ((CryptoRegionV2.word (spVal + 1040#32) 1 outW).asSep ⋆ ·)
      (wordRegionV2_congr (spVal + 1040#32 + 4#32) 40 _ _ fun i hi => by
        unfold extPack40
        by_cases h10 : i < 10
        · simp [h10]
        · by_cases h20 : i < 20
          · simp [h10, h20, show 11 + (i - 10) = 1 + i by omega]
          · by_cases h30 : i < 30
            · simp [h10, h20, h30, show 21 + (i - 20) = 1 + i by omega]
            · simp [h10, h20, h30, show 31 + (i - 30) = 1 + i by omega])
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
    have hAll := carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2
      (carve_sep_chain2 hS1 hS2) hS3) hS4) hS5) hS6
    rw [hOutSplit,
      show (CryptoRegionV2.word spBase 612 stackW).asSep ⋆
          ((CryptoRegionV2.word (spVal + 1040#32) 1 outW).asSep ⋆
            ExtPointRegion (spVal + 1040#32 + 4#32)
              (fun i => outW (1 + i)) (fun i => outW (11 + i))
              (fun i => outW (21 + i)) (fun i => outW (31 + i))) =
        (CryptoRegionV2.word spBase 612 stackW).asSep ⋆
          (CryptoRegionV2.word (spVal + 1040#32) 1 outW).asSep ⋆
          ExtPointRegion (spVal + 1040#32 + 4#32)
            (fun i => outW (1 + i)) (fun i => outW (11 + i))
            (fun i => outW (21 + i)) (fun i => outW (31 + i)) by ac_rfl] at hAll
    exact hAll
  obtain ⟨n, st', stackW', xW, yW, zW, tW, hB, hLog, hPc', hSp', _, hMem', hValid, hCompl, _, _⟩ :=
    bao1xBoot0_decompress_correct env stFromCall (Eq r6) spBase (spVal + 1040#32) (spVal + 1320#32)
      0x6000_ad70#32 stackW outW (fun i => outW (1 + i)) (fun i => outW (11 + i))
      (fun i => outW (21 + i)) (fun i => outW (31 + i)) pkB
      hPc (hSp.trans hSpEq) hA0 hA1 hRa (by decide) (by omega) (by omega)
      (by omega) (by omega) (by omega) hMem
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
theorem combohashPrehashedConsistent_to_prehashedMmio {env : MmioEnv 32} {n : Nat}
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
theorem combohashStrictConsistent_to_strictMmio {env : MmioEnv 32} {n : Nat}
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
theorem bao1xBoot0_rfc8032_obligation2_verifyPrehashed {env : MmioEnv 32}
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
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hBaseSram : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTopSram : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hLeaf : LEAF_STACK_BYTES = 16384 := rfl
  let calWords : Nat := 4016
  let spCal : BitVec 32 := spVal - 16384#32
  have hSpCalTo : spCal.toNat = spVal.toNat - 16384 := by
    dsimp only [spCal]; rw [BitVec.toNat_sub]
    have h1 : 2 ^ 32 - (16384#32 : BitVec 32).toNat + spVal.toNat =
        2 ^ 32 + (spVal.toNat - 16384) := by
      have : (16384#32 : BitVec 32).toNat = 16384 := rfl; omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSpEq : spVal = spCal + BitVec.ofNat 32 (4 * (calWords + 80)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSpCalTo, show (BitVec.ofNat 32 (4 * (calWords + 80))).toNat = 16384 by
      decide, Nat.mod_eq_of_lt (by omega)]; omega
  have hSpCalSram : InSramSpan spCal (4 * (calWords + 80)) := ⟨by omega, by omega⟩
  have hVkTo : (spVal + 408#32).toNat = spVal.toNat + 408 := bv32_add_ofNat_toNat_ow (by omega)
  have hSigTo : (spVal + 744#32).toNat = spVal.toNat + 744 := bv32_add_ofNat_toNat_ow (by omega)
  have hHTo : (spVal + 808#32).toNat = spVal.toNat + 808 := bv32_add_ofNat_toNat_ow (by omega)
  obtain ⟨stTotW, rStack, hSStack, hOutStack, _⟩ :=
    mem_carve_sram_words_from hRun.stSigCall.mach.data.dmem hRun.stSigCall.mach.data.dmem
      spCal (calWords + 80) hSram hSpCalSram (fun _ _ => rfl)
  have hVkAg : ∀ i < 192, rStack.get? (spVal + 408#32 + BitVec.ofNat 32 i) =
      hRun.stSigCall.mach.data.dmem.get? (spVal + 408#32 + BitVec.ofNat 32 i) := fun i hi =>
    hOutStack _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi)
  obtain ⟨A, P, axW, ayW, azW, atW, r2, hDecA, hPV, hPEqA, hBX, hBY, hBZ, hBT,
    hAX, hAY, hAZ, hAT, hSVk, hOut2, _⟩ :=
    memHasVerifyingKey_to_verifyingKeyRegion (by omega) (memHasVerifyingKey_of_agree hVkAg hVk)
  let hasherBs := CombohashDriver.sha512HasherStateBytes payload
  have hHB : hasherBs = sha512HasherStateBytes payload := rfl
  have hHLen : hasherBs.length = 168 := by
    unfold hasherBs CombohashDriver.sha512HasherStateBytes
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, List.length_replicate, List.length_drop]; omega
  let hasherW : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt hasherBs (4 * j)
  obtain ⟨r3, hSH, hOut3, _⟩ := mem_carve_at r2 (spVal + 808#32) hasherBs (by omega) (fun i hi => by
    have hi' : i < 168 := by omega
    rw [hOut2 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi'),
        hOutStack _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi')]
    have hMb := mem_loadInt1_get? (hHash.1 i (by rw [← hHB]; omega))
    rw [← hHB] at hMb
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hMb)
  rw [← wordRegionV2_bytesU32LEAt (spVal + 808#32) 42 hasherBs hHLen] at hSH
  let sigB : Nat → UInt8 := fun i => UInt8.ofBitVec (hdr.signature.extractLsb' (8 * i) 8)
  obtain ⟨r4, hSSig, hOut4, _⟩ :=
    mem_carve_byte_from r3 (spVal + 744#32) 64 sigB (by decide) (fun i hi => by
      rw [hOut3 _ (by
            have := disjointSpan_sub_ge (a1 := spVal + 808#32) (n1 := 168) (a2 := spVal + 744#32)
              (n2 := 64) (by omega) (by omega) (Or.inr (by omega)) hi
            omega),
          hOut2 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi),
          hOutStack _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi)]
      exact mem_loadInt1_get? (hSig i hi))
  obtain ⟨r5, hSRoL, _, _⟩ :=
    mem_carve_rodata hRun.stSigCall.mach.data.dmem r4 RODATA_BASEPOINT_L_OFF 36 hLay (by decide)
      (fun i hi => by
        have hRoTo : (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF).toNat = 0x6001_6980 :=
          by decide
        rw [hOut4 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi),
            hOut3 _ (by
              have := disjointSpan_sub_ge (a1 := spVal + 808#32) (n1 := 168)
                (a2 := BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) (n2 := 36)
                (by omega) (by omega) (Or.inr (by omega)) hi
              omega),
            hOut2 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi),
            hOutStack _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi)])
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
  have hTake32 : ((List.range 64).map sigB).take 32 = (List.range 32).map sigB := by
    rw [← List.map_take, show (List.range 64).take 32 = List.range 32 by decide]
  have hDrop32 : ((List.range 64).map sigB).drop 32 =
      (List.range 32).map (fun i => sigB (32 + i)) := by
    rw [← List.map_drop, show (List.range 64).drop 32 = (List.range 32).map (32 + ·) by decide,
        List.map_map]; rfl
  have hChOw : PrehashedMmioConsistent hRun.stSigCall hRun.stSigRet payload
      (ed25519phDom2 1 [] ++ (List.range 32).map sigB ++ (List.range 32).map pkB ++
        sha512 payload) := by
    rw [hPkEq, ← hTake32, hSigEq]
    exact combohashPrehashedConsistent_to_prehashedMmio hCh
  have hVkDom : (spVal + 408#32).toNat + 192 ≤
        (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤
        (spVal + 408#32).toNat := by
    have hDom : (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat = 0x6001_4624 := by
      decide
    exact Or.inr (by omega)
  let ow : OuterWrapperContracts env := { hLive := hLive, verifyRaw := vr }
  obtain ⟨hSLt, hSpec⟩ :=
    bao1xBoot0_verify_prehashed_sound env ow calWords ⟨by decide, hVrStack⟩
      hRun.stSigCall (Eq r5) spCal (spVal + 408#32) (spVal + 808#32) (spVal + 744#32)
      0x6000_b66a#32 stTotW (fun i => stTotW (calWords + i)) axW ayW azW atW hasherW pkB sigB
      payload P (fun _ _ => rfl) hNorm.2.2.1 (hSpSig.trans hSpEq) hA0 hA1 hA2 hNorm.2.2.2.1
      (by decide) (by omega) hSpCalSram (by omega) (by omega) hVkDom (by omega) (by omega)
      (by omega) (by omega) hBX hBY hBZ hBT hAX hAY hAZ hAT hLayF hMem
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
theorem bao1xBoot0_rfc8032_obligation3_verifyStrict {env : MmioEnv 32}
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
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hBaseSram : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTopSram : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hLeaf : LEAF_STACK_BYTES = 16384 := rfl
  let calWords : Nat := 3992
  let spCal : BitVec 32 := spVal - 16384#32
  have hSpCalTo : spCal.toNat = spVal.toNat - 16384 := by
    dsimp only [spCal]; rw [BitVec.toNat_sub]
    have h1 : 2 ^ 32 - (16384#32 : BitVec 32).toNat + spVal.toNat =
        2 ^ 32 + (spVal.toNat - 16384) := by
      have : (16384#32 : BitVec 32).toNat = 16384 := rfl; omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSpEq : spVal = spCal + BitVec.ofNat 32 (4 * (calWords + 104)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSpCalTo, show (BitVec.ofNat 32 (4 * (calWords + 104))).toNat = 16384 by
      decide, Nat.mod_eq_of_lt (by omega)]; omega
  have hSpCalSram : InSramSpan spCal (4 * (calWords + 104)) := ⟨by omega, by omega⟩
  have hVkTo : (spVal + 408#32).toNat = spVal.toNat + 408 := bv32_add_ofNat_toNat_ow (by omega)
  have hSigTo : (spVal + 744#32).toNat = spVal.toNat + 744 := bv32_add_ofNat_toNat_ow (by omega)
  let msgPtr := hRun.stSigCall.mach.data.regs.get .a1
  have hA2To : (hRun.stSigCall.mach.data.regs.get .a2).toNat = msg.length := by
    rw [hA2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMsgLen]
  rw [hA2To] at hDMsg hMsgNoWrap
  obtain ⟨stTotW, rStack, hSStack, hOutStack, _⟩ :=
    mem_carve_sram_words_from hRun.stSigCall.mach.data.dmem hRun.stSigCall.mach.data.dmem
      spCal (calWords + 104) hSram hSpCalSram (fun _ _ => rfl)
  have hVkAg : ∀ i < 192, rStack.get? (spVal + 408#32 + BitVec.ofNat 32 i) =
      hRun.stSigCall.mach.data.dmem.get? (spVal + 408#32 + BitVec.ofNat 32 i) := fun i hi =>
    hOutStack _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi)
  obtain ⟨A, P, axW, ayW, azW, atW, r2, hDecA, hPV, hPEqA, hBX, hBY, hBZ, hBT,
    hAX, hAY, hAZ, hAT, hSVk, hOut2, _⟩ :=
    memHasVerifyingKey_to_verifyingKeyRegion (by omega) (memHasVerifyingKey_of_agree hVkAg hVk)
  let sigB : Nat → UInt8 := fun i => UInt8.ofBitVec (hdr.signature.extractLsb' (8 * i) 8)
  obtain ⟨r3, hSSig, hOut3, _⟩ :=
    mem_carve_byte_from r2 (spVal + 744#32) 64 sigB (by decide) (fun i hi => by
      rw [hOut2 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi),
          hOutStack _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi)]
      exact mem_loadInt1_get? (hSig i hi))
  have hRomAg3 : ∀ off len, off + len ≤ bao1xBoot0Size →
      ∀ i < len, r3.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
        hRun.stSigCall.mach.data.dmem.get?
          (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) := fun off len hFit i hi => by
    have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
    have hSz : bao1xBoot0Size = 93296 := rfl
    have hOffTo : (BOOT0_START + BitVec.ofNat 32 off).toNat = 0x6000_0000 + off :=
      bv32_add_ofNat_toNat_ow (by omega)
    rw [hOut3 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi),
        hOut2 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi),
        hOutStack _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi)]
  obtain ⟨r4, hSRoL, hOut4, _⟩ :=
    mem_carve_rodata hRun.stSigCall.mach.data.dmem r3 RODATA_BASEPOINT_L_OFF 36 hLay (by decide)
      (hRomAg3 _ _ (by decide))
  obtain ⟨r5, hSRoOne, hOut5, _⟩ :=
    mem_carve_rodata hRun.stSigCall.mach.data.dmem r4 RODATA_FE2625_ONE_OFF 40 hLay (by decide)
      (fun i hi => by
        have hL : (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF).toNat = 0x6001_6980 := by
          decide
        have h1 : (BOOT0_START + BitVec.ofNat 32 RODATA_FE2625_ONE_OFF).toNat = 0x6001_6830 := by
          decide
        rw [hOut4 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi)]
        exact hRomAg3 _ _ (by decide) i hi)
  obtain ⟨r6, hSRoD, hOut6, _⟩ :=
    mem_carve_rodata hRun.stSigCall.mach.data.dmem r5 RODATA_EDWARDS_D_OFF 40 hLay (by decide)
      (fun i hi => by
        have hL : (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF).toNat = 0x6001_6980 := by
          decide
        have h1 : (BOOT0_START + BitVec.ofNat 32 RODATA_FE2625_ONE_OFF).toNat = 0x6001_6830 := by
          decide
        have h2 : (BOOT0_START + BitVec.ofNat 32 RODATA_EDWARDS_D_OFF).toNat = 0x6001_6920 := by
          decide
        rw [hOut5 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi),
            hOut4 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi)]
        exact hRomAg3 _ _ (by decide) i hi)
  obtain ⟨r7, hSRoI, _, _⟩ :=
    mem_carve_rodata hRun.stSigCall.mach.data.dmem r6 RODATA_SQRT_M1_OFF 40 hLay (by decide)
      (fun i hi => by
        have hL : (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF).toNat = 0x6001_6980 := by
          decide
        have h1 : (BOOT0_START + BitVec.ofNat 32 RODATA_FE2625_ONE_OFF).toNat = 0x6001_6830 := by
          decide
        have h2 : (BOOT0_START + BitVec.ofNat 32 RODATA_EDWARDS_D_OFF).toNat = 0x6001_6920 := by
          decide
        have h3 : (BOOT0_START + BitVec.ofNat 32 RODATA_SQRT_M1_OFF).toNat = 0x6001_6948 := by
          decide
        rw [hOut6 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi),
            hOut5 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inl (by omega)) hi),
            hOut4 _ (disjointSpan_sub_ge (by omega) (by omega) (Or.inr (by omega)) hi)]
        exact hRomAg3 _ _ (by decide) i hi)
  let pkB : Nat → UInt8 := fun i =>
    UInt8.ofBitVec ((bao1xBoot0Pubkeys hRun.k).pk.extractLsb' (8 * i) 8)
  have hChRest := carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2
    (carve_sep_chain2 hSVk hSSig) hSRoL) hSRoOne) hSRoD) hSRoI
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
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hMsgF := msgPreservingFrame_of_sep_eq hMsgMem hSpCalSram (by omega) hMsgDisjSt hRestUnique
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
    have hAll := carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2 (carve_sep_chain2
      (carve_sep_chain2 (carve_sep_chain2 hSStack hSVk) hSSig) hSRoL) hSRoOne) hSRoD) hSRoI
    rw [wordRegionV2_split_at spCal calWords 104 stTotW (by decide)] at hAll
    exact hAll
  have hPkEq : (List.range 32).map pkB = bv256ToLEBytes (bao1xBoot0Pubkeys hRun.k).pk :=
    (bv256ToLEBytes_eq_map _).symm
  have hSigEq : (List.range 64).map sigB = bv512ToLEBytes hdr.signature :=
    (bv512ToLEBytes_eq_map _).symm
  have hTake32 : ((List.range 64).map sigB).take 32 = (List.range 32).map sigB := by
    rw [← List.map_take, show (List.range 64).take 32 = List.range 32 by decide]
  have hDrop32 : ((List.range 64).map sigB).drop 32 =
      (List.range 32).map (fun i => sigB (32 + i)) := by
    rw [← List.map_drop, show (List.range 64).drop 32 = (List.range 32).map (32 + ·) by decide,
        List.map_map]; rfl
  have hChOw : StrictMmioConsistent hRun.stSigCall hRun.stSigRet
      ((List.range 32).map sigB ++ (List.range 32).map pkB ++ msg) := by
    rw [hPkEq, ← hTake32, hSigEq]
    exact combohashStrictConsistent_to_strictMmio hCh
  have hVkDom : (spVal + 408#32).toNat + 192 ≤
        (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤
        (spVal + 408#32).toNat := by
    have hDom : (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat = 0x6001_4624 := by
      decide
    exact Or.inr (by omega)
  let ow : OuterWrapperContracts env := { hLive := hLive, verifyRaw := vr }
  obtain ⟨hSLt, _, _, hNSR, hNSP, hDecImp, hSpec⟩ :=
    bao1xBoot0_verify_strict_sound env ow calWords ⟨by decide, hVrStack⟩
      hRun.stSigCall (Eq r7) spCal (spVal + 408#32) msgPtr (spVal + 744#32) 0x6000_b5c4#32
      stTotW (fun i => stTotW (calWords + i)) axW ayW azW atW pkB sigB msg P
      hNorm.2.2.1 (hSpSig.trans hSpEq) hA0 rfl hA2 hA3 hNorm.2.2.2.1 (by decide)
      (by omega) hSpCalSram (by omega) (by omega) hVkDom hMsgLen hMsgNoWrap hRemAl
      (by omega) (by omega) hBX hBY hBZ hBT hAX hAY hAZ hAT hLayF hMsgF hMem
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
    have hx2 : feMul R'.X (feInv R'.Z) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h256 : 2 ^ (8 * 32) = 2 * 2 ^ 255 := by decide +kernel
    have hMod256 : (feMul R'.Y (feInv R'.Z) + feMul R'.X (feInv R'.Z) % 2 * 2 ^ 255) %
        2 ^ (8 * 32) = feMul R'.Y (feInv R'.Z) + feMul R'.X (feInv R'.Z) % 2 * 2 ^ 255 :=
      Nat.mod_eq_of_lt (by rw [h256]; omega)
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
    exact bao1xBoot0_rfc8032_obligation2_verifyPrehashed vr (by omega) hLive hRun hSpSig
      (hPhFirstRet hAad0) payload hFrame hDvk hDh hDs hNorm hA0 hA1 hA2 hVk hSig hHash hCh hRes0
  · refine ⟨payload, hPLen, hPMem, ?_⟩
    simp only [hAadNz, ↓reduceIte]
    have hShaLen : (sha256Digest (sha512 payload)).length = 32 := State.toBEBytes_length _
    have hMsgLenLt : (aad ++ sha256Digest (sha512 payload)).length < 2 ^ 32 := by
      rw [List.length_append, hShaLen]; omega
    exact ⟨hAadLe, aad, hALen, hAMem,
      bao1xBoot0_rfc8032_obligation3_verifyStrict vr hVrStack hLive hRun hSpSig
        (hMsgNoWrap hAadNz) (hStFirstRet hAadNz) (aad ++ sha256Digest (sha512 payload))
        hMsgLenLt (by intro h; rw [List.length_append, hShaLen] at h; omega)
        hFrame hDvk hDm hDs hNorm hA0 hA3 hVk hSig hMsg hMLen hCh hRes0⟩

end

/-! ## 5. Axiom Purity Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.layoutPreservingFrame_of_sram_carve'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layoutPreservingFrame_of_sram_carve

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.msgPreservingFrame_of_sram_carve'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms msgPreservingFrame_of_sram_carve

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.memHasVerifyingKey_to_verifyingKeyRegion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memHasVerifyingKey_to_verifyingKeyRegion

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rfc8032_obligation1_decompress_exec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_rfc8032_obligation1_decompress_exec

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rfc8032_obligation1_decompress'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_rfc8032_obligation1_decompress

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.combohashPrehashedConsistent_to_prehashedMmio'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms combohashPrehashedConsistent_to_prehashedMmio

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rfc8032_obligation2_verifyPrehashed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_rfc8032_obligation2_verifyPrehashed

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rfc8032_obligation3_verifyStrict'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_rfc8032_obligation3_verifyStrict

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
