/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Rfc8032Bridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0RustEntryPolicyProof
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Grand Finale: Zero-Cryptographic-Assumption RFC 8032 Ed25519ph & Strict Ed25519 Verification
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Finale`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` end-to-end machine-code closure directly over official `v0.10.0` `bao1x-boot0.img`:
1. **`sha512CompressBlocksContract_concrete`:** Zero-assumption instantiation of
   `Sha512CompressBlocksContract env` from
   `Boot0Ed25519CombohashDrivers.bao1xBoot0_combohash_sha512_compress_blocks_reads`.
2. **`bao1xBoot0_verify_raw_correct` (`0x6001_2cfe..0x6001_3802`, ALL 837 RV32IMAC insns):**
   Composes `vr_seg_a1_init`, `vr_seg_a2_update`, `vr_seg_a3_finalize`, `vr_seg_a4_digest`,
   `bao1xBoot0_verify_raw_scalar_naf_correct`, `bao1xBoot0_verify_raw_straus_compress_correct`,
   and `bao1xBoot0_verify_raw_prep_digest_eq` with **ZERO unproved callees**, dynamically carving
   and re-gluing read-only `msgPtr` and `.rodata` slices so `msgPtr` may arbitrarily alias
   read-only `vkPtr`, `sigPtr`, or `.rodata`.
3. **`verifyRawContract_concrete` & `outerWrapperContracts_concrete_nonvacuous`:**
   Discharges the sole remaining contract parameter of `Boot0Ed25519OuterWrappers` and
   `Boot0Ed25519Rfc8032Bridge` (`stackWords = 1856 ≤ 3992`) and proves zero-hypothesis concrete
   inhabitation of `OuterWrapperContracts env` (closing Audit R94 `P2-1`).
4. **`bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`:**
   Instantiates `SigCheckRunContract env rfc8032Ed25519phOracle hRun` with **ZERO cryptographic
   assumptions**, given ONLY external `CombohashDoneLiveness env`, caller SRAM frame
   `InSramSpan spVal 1352`, strict-arm `hMsgNoWrap`, and the 3 multi-call-safe event-count/`sp`-
   scoped `FirstReturnSteps` premises (`hRun.disc ≠ 0#32`, `(countOpt2Ifstart, countDigestReads)`
   = `(1, 32)` / `(1, 16)` or `pfx = []`).
5. **`bao1xBoot0_rustEntry_rfc8032_endToEnd`:**
   Composes `Boot0RustEntryPolicyProof.bao1xBoot0_rustEntry_boot_policy` with
   `bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`, establishing genuine RFC 8032 Ed25519ph /
   strict Ed25519 `ImageAcceptedUnderKey` and developer-key `SecretsWipedStrongSpec` directly on
   `v0.10.0` `bao1x-boot0.img` with **ZERO cryptographic oracle assumptions**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Read-Only Map Carving, Un-Carving, & SRAM Layout Preservation Helpers -/

private theorem bv32_in_span_iff_fin {a k : BitVec 32} {n : Nat}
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

private theorem disjoint_sub_ge_fin {a1 a2 : BitVec 32} {n1 n2 : Nat}
    (h1 : a1.toNat + n1 ≤ 2 ^ 32) (h2 : a2.toNat + n2 ≤ 2 ^ 32)
    (hDisj : a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat) {i : Nat} (hi : i < n2) :
    n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat := by
  by_cases hGe : n1 ≤ (a2 + BitVec.ofNat 32 i - a1).toNat
  · exact hGe
  · exfalso
    have hIn := (bv32_in_span_iff_fin h1).mp (Nat.lt_of_not_ge hGe)
    have hAdd : (a2 + BitVec.ofNat 32 i).toNat = a2.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
    rw [hAdd] at hIn
    rcases hDisj with hL | hR <;> omega

private theorem not_mem_of_get?_none_fin {m : Mem 32} {k : BitVec 32}
    (h : m.get? k = none) : k ∉ m := by
  intro hm
  rw [Std.ExtHashMap.get?_eq_getElem?] at h
  have hS : m[k]?.isSome = true := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm
  rw [h] at hS; cases hS

private theorem foldl_erase_get?_fin (base : BitVec 32) :
    ∀ (n : Nat) (m : Mem 32), n ≤ 2 ^ 32 → ∀ (k : BitVec 32),
      ((List.range n).foldl (fun acc i => acc.erase (base + BitVec.ofNat 32 i)) m).get? k =
        if n ≤ (k - base).toNat then m.get? k else none
  | 0, m, _, k => by simp
  | n + 1, m, hLen, k => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase,
        ← Std.ExtHashMap.get?_eq_getElem?, foldl_erase_get?_fin base n m (by omega) k]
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

private theorem carve_at_fin (dmem : Mem 32) (base : BitVec 32) (bs : List UInt8)
    (hLen : bs.length ≤ 2 ^ 32)
    (hGet : ∀ i (hi : i < bs.length), dmem.get? (base + BitVec.ofNat 32 i) = some bs[i]) :
    ∃ rest : Mem 32,
      (Eq (bs.At base) ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, bs.length ≤ (k - base).toNat → rest.get? k = dmem.get? k) := by
  let rest : Mem 32 :=
    (List.range bs.length).foldl (fun acc i => acc.erase (base + BitVec.ofNat 32 i)) dmem
  have hRestGet : ∀ k : BitVec 32,
      rest.get? k = if bs.length ≤ (k - base).toNat then dmem.get? k else none :=
    foldl_erase_get?_fin base bs.length dmem hLen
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
    · exact not_mem_of_get?_none_fin (by rw [hRestGet k, ite_eq_right (by omega)]) hk.2
    · exact not_mem_of_get?_none_fin
        (by rw [Std.ExtHashMap.get?_eq_getElem?, get?_At bs base k hLen,
                List.getElem?_eq_none (by omega)]) hk.1
  refine ⟨rest, ?_, fun k hk => by rw [hRestGet k, ite_eq_left hk]⟩
  rw [LeanQbe.T.sep_iff]
  exact ⟨bs.At base, rest, hUnion, hInter, rfl, rfl⟩

private theorem loadInt1_get?_fin {dmem : Mem 32} {a : BitVec 32} {b : UInt8}
    (h : Mem.loadInt dmem a 1 = some (b.toNat : Int)) : dmem.get? a = some b := by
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

private theorem carve_rodata_fin (dmem0 dmem : Mem 32) (off len : Nat)
    (hLayout : Bao1xMmioMemLayout dmem0) (hFit : off + len ≤ bao1xBoot0Size)
    (hAgree : ∀ i < len, dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
      dmem0.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.rodata off len).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, len ≤ (k - (BOOT0_START + BitVec.ofNat 32 off)).toNat →
        rest.get? k = dmem.get? k) := by
  let bs : List UInt8 := (List.range len).map (fun i => boot0ByteAt (off + i))
  have hLen : bs.length = len := by simp [bs]
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hGet : ∀ i (hi : i < bs.length),
      dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) = some bs[i] := by
    intro i hi; have hi' : i < len := by omega
    rw [hAgree i hi', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hL := loadInt1_get?_fin (hLayout.2.1 (off + i) (by omega))
    simpa [bs, List.getElem_map, List.getElem_range] using hL
  obtain ⟨rest, hSep, hOut⟩ := carve_at_fin dmem (BOOT0_START + BitVec.ofNat 32 off)
    bs (by omega) hGet
  have hRo : (CryptoRegionV2.rodata off len).asSep =
      Eq (bs.At (BOOT0_START + BitVec.ofNat 32 off)) := rfl
  rw [← hRo] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (by omega)⟩

private theorem carve_byte_fin (dmem : Mem 32) (base : BitVec 32) (n : Nat)
    (f : Nat → UInt8) (hLen : n ≤ 2 ^ 32)
    (hGet : ∀ i < n, dmem.get? (base + BitVec.ofNat 32 i) = some (f i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.byte base n f).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, n ≤ (k - base).toNat → rest.get? k = dmem.get? k) := by
  let bs : List UInt8 := (List.range n).map f
  have hBLen : bs.length = n := by simp [bs]
  obtain ⟨rest, hSep, hOut⟩ := carve_at_fin dmem base bs (by omega) (fun i hi => by
    have hi' : i < n := by omega
    simpa [bs, List.getElem_map, List.getElem_range] using hGet i hi')
  have hB : (CryptoRegionV2.byte base n f).asSep = Eq (bs.At base) := rfl
  rw [← hB] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (by omega)⟩

private theorem sep_carve_rest {W R : Mem 32 → Prop} {d mRest mRest' : Mem 32}
    (h1 : (W ⋆ Eq mRest) d) (h2 : (R ⋆ Eq mRest') mRest) :
    (W ⋆ R ⋆ Eq mRest') d := by
  have h12 : (W ⋆ (R ⋆ Eq mRest')) d := by
    rw [LeanQbe.T.sep_iff] at h1 h2 ⊢
    rcases h1 with ⟨mW, _, hu1, hi1, hW, rfl⟩
    rcases h2 with ⟨mR, _, hu2, hi2, hR, rfl⟩
    refine ⟨mW, mR.union mRest', by rw [hu2]; exact hu1, by rw [hu2]; exact hi1, hW, ?_⟩
    rw [LeanQbe.T.sep_iff]
    exact ⟨mR, mRest', rfl, hi2, hR, rfl⟩
  exact sep_ac (by ac_rfl) h12

private theorem sep_uncarve_rest {W : Mem 32 → Prop} {mR mRest mRest' d : Mem 32}
    (h1 : (W ⋆ Eq mR ⋆ Eq mRest') d) (hSplit : (Eq mR ⋆ Eq mRest') mRest) :
    (W ⋆ Eq mRest) d := by
  have h1' : (W ⋆ (Eq mR ⋆ Eq mRest')) d := sep_ac (by ac_rfl) h1
  rw [LeanQbe.T.sep_iff] at h1' hSplit ⊢
  rcases h1' with ⟨mW, m2, hu1, hi1, hW, h2⟩
  rw [LeanQbe.T.sep_iff] at h2
  rcases h2 with ⟨mR', mRest'', hu2, _, rfl, rfl⟩
  rcases hSplit with ⟨mR0, mRest0, huS, _, rfl, rfl⟩
  exact ⟨mW, mRest, by rw [← huS, hu2]; exact hu1, by rw [← huS, hu2]; exact hi1, hW, rfl⟩

private theorem sep_reattach_rest {W F : Mem 32 → Prop} {mRest d : Mem 32}
    (h1 : (W ⋆ Eq mRest) d) (hF : F mRest) : (W ⋆ F) d := by
  rw [LeanQbe.T.sep_iff] at h1 ⊢
  rcases h1 with ⟨mW, _, hu, hi, hW, rfl⟩
  exact ⟨mW, mRest, hu, hi, hW, hF⟩

private theorem sep_get?_out_eq {base : BitVec 32} {bs : List UInt8} {mRest d : Mem 32}
    (hLen : bs.length ≤ 2 ^ 32) (hSep : (Eq (bs.At base) ⋆ Eq mRest) d)
    {k : BitVec 32} (hOut : bs.length ≤ (k - base).toNat) :
    d.get? k = mRest.get? k := by
  rw [LeanQbe.T.sep_iff] at hSep
  rcases hSep with ⟨_, _, hu, _, rfl, rfl⟩
  rw [← hu, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union, get?_At bs base k hLen,
      ← Std.ExtHashMap.get?_eq_getElem?, List.getElem?_eq_none hOut, Option.or_none]

private theorem word_toBytes_len_fin (base : BitVec 32) (n : Nat) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word base n w).toBytes.length = 4 * n := by
  have h1 : ∀ l : List Nat,
      (l.flatMap (fun i => Int.toBytes 4 (w i).toInt)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ tl ih => simp [List.flatMap_cons, Int.toBytes_length, ih]; omega
  simpa [CryptoRegionV2.toBytes] using h1 (List.range n)

private theorem sep_word_get?_out {base : BitVec 32} {n : Nat} {w : Nat → BitVec 32}
    {mRest d : Mem 32} (hLen : 4 * n ≤ 2 ^ 32)
    (hSep : ((CryptoRegionV2.word base n w).asSep ⋆ Eq mRest) d)
    {k : BitVec 32} (hOut : 4 * n ≤ (k - base).toNat) :
    d.get? k = mRest.get? k := by
  let bs := (CryptoRegionV2.word base n w).toBytes
  have hL : bs.length = 4 * n := word_toBytes_len_fin base n w
  exact sep_get?_out_eq (base := base) (bs := bs) (hL ▸ hLen) hSep (hL ▸ hOut)

private theorem sep_byte_get?_out {base : BitVec 32} {n : Nat} {f : Nat → UInt8}
    {mRest d : Mem 32} (hLen : n ≤ 2 ^ 32)
    (hSep : ((CryptoRegionV2.byte base n f).asSep ⋆ Eq mRest) d)
    {k : BitVec 32} (hOut : n ≤ (k - base).toNat) :
    d.get? k = mRest.get? k := by
  let bs := (List.range n).map f
  have hL : bs.length = n := by simp [bs]
  exact sep_get?_out_eq (base := base) (bs := bs) (hL ▸ hLen) hSep (hL ▸ hOut)

private theorem loadInt_eq_of_get?_fin {m1 m2 : Mem 32} {a : BitVec 32} {n : Nat}
    (h : ∀ i < n, m1.get? (a + BitVec.ofNat 32 i) = m2.get? (a + BitVec.ofNat 32 i)) :
    Mem.loadInt m1 a n = Mem.loadInt m2 a n := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 2; apply List.map_congr_left
  intro i hi; exact h i (List.mem_range.mp hi)

private theorem sram_addr_not_m0_m1_fin {a : BitVec 32}
    (hLo : SRAM_BASE.toNat ≤ a.toNat) (hHi : a.toNat < SRAM_TOP.toNat) :
    ¬ (boot0Aperture a = .m0 ∨ boot0Aperture a = .m1) := by
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hHi4 : a.extractLsb' 28 4 = 0x6#4 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat]
    change (a.toNat >>> 28) % 16 = 6; omega
  unfold boot0Aperture; rw [hHi4]; decide

private theorem layout_of_sram_replace2 {d0 d1 mRest : Mem 32} {spBase pOut : BitVec 32}
    {nW : Nat} {w0 w1 : Nat → BitVec 32} {o0 : Nat → BitVec 32} {o1 : Nat → UInt8}
    (hLay0 : Bao1xMmioMemLayout d0)
    (hSpSr : InSramSpan spBase (4 * nW)) (hOutSr : InSramSpan pOut 32)
    (hM0 : ((CryptoRegionV2.word spBase nW w0).asSep ⋆
      (CryptoRegionV2.word pOut 8 o0).asSep ⋆ Eq mRest) d0)
    (hM1 : ((CryptoRegionV2.word spBase nW w1).asSep ⋆
      (CryptoRegionV2.byte pOut 32 o1).asSep ⋆ Eq mRest) d1) :
    Bao1xMmioMemLayout d1 := by
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hSpNW : spBase.toNat + 4 * nW ≤ 2 ^ 32 := by have := hSpSr.2; omega
  have hOutNW : pOut.toNat + 32 ≤ 2 ^ 32 := by have := hOutSr.2; omega
  have hAg : ∀ k : BitVec 32, 4 * nW ≤ (k - spBase).toNat → 32 ≤ (k - pOut).toNat →
      d1.get? k = d0.get? k := fun k hk1 hk2 => by
    have h0' : ((CryptoRegionV2.word spBase nW w0).asSep ⋆
        ((CryptoRegionV2.word pOut 8 o0).asSep ⋆ Eq mRest)) d0 := sep_ac (by ac_rfl) hM0
    rw [LeanQbe.T.sep_iff] at h0'
    rcases h0' with ⟨mW0, mR0, hu0, hi0, hW0, hR0⟩
    have h1' : ((CryptoRegionV2.word spBase nW w1).asSep ⋆
        ((CryptoRegionV2.byte pOut 32 o1).asSep ⋆ Eq mRest)) d1 := sep_ac (by ac_rfl) hM1
    rw [LeanQbe.T.sep_iff] at h1'
    rcases h1' with ⟨mW1, mR1, hu1, hi1, hW1, hR1⟩
    have hg0 : d0.get? k = mR0.get? k := sep_word_get?_out (by omega)
      (by rw [LeanQbe.T.sep_iff]; exact ⟨mW0, mR0, hu0, hi0, hW0, rfl⟩) hk1
    have hg0' : mR0.get? k = mRest.get? k := sep_word_get?_out (by decide) hR0 hk2
    have hg1 : d1.get? k = mR1.get? k := sep_word_get?_out (by omega)
      (by rw [LeanQbe.T.sep_iff]; exact ⟨mW1, mR1, hu1, hi1, hW1, rfl⟩) hk1
    have hg1' : mR1.get? k = mRest.get? k := sep_byte_get?_out (by decide) hR1 hk2
    rw [hg1, hg1', ← hg0', ← hg0]
  have hRomEq : ∀ off k, off + k ≤ bao1xBoot0Size →
      Mem.loadInt d1 (BOOT0_START + BitVec.ofNat 32 off) k =
      Mem.loadInt d0 (BOOT0_START + BitVec.ofNat 32 off) k := fun off k hFit =>
    loadInt_eq_of_get?_fin fun i hi => by
      have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
      have hS : SRAM_BASE.toNat = 0x6100_0000 := by decide
      have hSz : bao1xBoot0Size = 93296 := rfl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hAg _
        (disjoint_sub_ge_fin (a2 := BOOT0_START) (n2 := bao1xBoot0Size)
          hSpNW (by omega) (Or.inr (by have := hSpSr.1; omega)) (by omega))
        (disjoint_sub_ge_fin (a2 := BOOT0_START) (n2 := bao1xBoot0Size)
          hOutNW (by omega) (Or.inr (by have := hOutSr.1; omega)) (by omega))
  refine ⟨?_, fun off h => (hRomEq off 1 (by omega)).trans (hLay0.2.1 off h),
    fun off h => (hRomEq off 2 h).trans (hLay0.2.2.1 off h),
    fun off h => (hRomEq off 4 h).trans (hLay0.2.2.2 off h)⟩
  intro addr hAp wBytes hw
  have h1 : 4 * nW ≤ (addr - spBase).toNat := by
    by_cases hGe : 4 * nW ≤ (addr - spBase).toNat
    · exact hGe
    · exfalso; have hIn := (bv32_in_span_iff_fin hSpNW).mp (Nat.lt_of_not_ge hGe)
      exact sram_addr_not_m0_m1_fin (by have := hSpSr.1; omega) (by have := hSpSr.2; omega) hAp
  have h2 : 32 ≤ (addr - pOut).toNat := by
    by_cases hGe : 32 ≤ (addr - pOut).toNat
    · exact hGe
    · exfalso; have hIn := (bv32_in_span_iff_fin hOutNW).mp (Nat.lt_of_not_ge hGe)
      exact sram_addr_not_m0_m1_fin (by have := hOutSr.1; omega) (by have := hOutSr.2; omega) hAp
  have hNone0 : d0.get? addr = none := by
    have hL1 := hLay0.1 addr hAp 1 (by decide)
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hL1
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hL1
    cases hG : d0.get? addr with
    | none => rfl
    | some _ => rw [hG] at hL1; simp at hL1
  have hNone : d1.get? addr = none := (hAg addr h1 h2).trans hNone0
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases wBytes with
  | zero => omega
  | succ m =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, BitVec.add_zero, List.mapM_cons, id_eq, hNone, Option.bind_eq_bind]
    rfl

private theorem cal12_to_rvCalleeSaved {rf0 rf1 : RegFile 32}
    (h : cal12OfRf rf1 =
      ⟨rf0.get .s0, rf0.get .s1, rf0.get .s2, rf0.get .s3, rf0.get .s4, rf0.get .s5,
       rf0.get .s6, rf0.get .s7, rf0.get .s8, rf0.get .s9, rf0.get .s10, rf0.get .s11⟩) :
    ∀ r ∈ rvCalleeSaved, rf1.get r = rf0.get r := by
  intro r hr
  simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg CurveCal12.s0 h
  · exact congrArg CurveCal12.s1 h
  · exact congrArg CurveCal12.s2 h
  · exact congrArg CurveCal12.s3 h
  · exact congrArg CurveCal12.s4 h
  · exact congrArg CurveCal12.s5 h
  · exact congrArg CurveCal12.s6 h
  · exact congrArg CurveCal12.s7 h
  · exact congrArg CurveCal12.s8 h
  · exact congrArg CurveCal12.s9 h
  · exact congrArg CurveCal12.s10 h
  · exact congrArg CurveCal12.s11 h

private theorem glue_word_fin (p : BitVec 32) (n1 n2 : Nat) (w1 w2 : Nat → BitVec 32)
    (h : 4 * (n1 + n2) ≤ 2 ^ 32) :
    ∃ w, (CryptoRegionV2.word p n1 w1).asSep ⋆
         (CryptoRegionV2.word (p + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
         (CryptoRegionV2.word p (n1 + n2) w).asSep := by
  let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
  refine ⟨w, ?_⟩
  rw [wordRegionV2_split_at p n1 n2 w h,
      wordRegionV2_congr p n1 w w1 (fun i hi => by dsimp only [w]; simp [hi]),
      wordRegionV2_congr _ n2 (fun i => w (n1 + i)) w2 (fun i _ => by
        dsimp only [w]; simp only [show ¬(n1 + i < n1) by omega, ↓reduceIte]
        exact congrArg w2 (by omega))]

private theorem glue_byte_fin (p : BitVec 32) (n1 n2 : Nat) (b1 b2 : Nat → UInt8)
    (h : n1 + n2 ≤ 2 ^ 32) :
    ∃ b, (CryptoRegionV2.byte p n1 b1).asSep ⋆
         (CryptoRegionV2.byte (p + BitVec.ofNat 32 n1) n2 b2).asSep =
         (CryptoRegionV2.byte p (n1 + n2) b).asSep := by
  let b : Nat → UInt8 := fun i => if i < n1 then b1 i else b2 (i - n1)
  refine ⟨b, ?_⟩
  rw [byteRegionV2_split_at p n1 n2 b h,
      byteRegionV2_congr p n1 b b1 (fun i hi => by dsimp only [b]; simp [hi]),
      byteRegionV2_congr _ n2 (fun i => b (n1 + i)) b2 (fun i _ => by
        dsimp only [b]; simp only [show ¬(n1 + i < n1) by omega, ↓reduceIte]
        exact congrArg b2 (by omega))]

private theorem split_stk1048_fin (spF : BitVec 32) (stkW : Nat → BitVec 32) :
    (CryptoRegionV2.word spF 1048 stkW).asSep =
      (CryptoRegionV2.word spF 2 stkW).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 42 (fun i => stkW (2 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 176#32) 48 (fun i => stkW (44 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 368#32) 16 (fun i => stkW (92 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 624#32) 16 (fun i => stkW (156 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 880#32) 16 (fun i => stkW (220 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 32 (fun i => stkW (284 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 42 (fun i => stkW (604 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 3976#32) 16 (fun i => stkW (994 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 (fun i => stkW (1035 + i))).asSep := by
  have stepL : ∀ (a b : Nat), a + b ≤ 1048 →
      (CryptoRegionV2.word spF (a + b) stkW).asSep =
      (CryptoRegionV2.word spF a stkW).asSep ⋆
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * a)) b (fun i => stkW (a + i))).asSep :=
    fun a b hab => wordRegionV2_split_at spF a b stkW (by omega)
  rw [show (1048 : Nat) = 1035 + 13 from rfl, stepL 1035 13 (by decide),
      show (1035 : Nat) = 1034 + 1 from rfl, stepL 1034 1 (by decide),
      show (1034 : Nat) = 1010 + 24 from rfl, stepL 1010 24 (by decide),
      show (1010 : Nat) = 994 + 16 from rfl, stepL 994 16 (by decide),
      show (994 : Nat) = 954 + 40 from rfl, stepL 954 40 (by decide),
      show (954 : Nat) = 924 + 30 from rfl, stepL 924 30 (by decide),
      show (924 : Nat) = 646 + 278 from rfl, stepL 646 278 (by decide),
      show (646 : Nat) = 604 + 42 from rfl, stepL 604 42 (by decide),
      show (604 : Nat) = 316 + 288 from rfl, stepL 316 288 (by decide),
      show (316 : Nat) = 284 + 32 from rfl, stepL 284 32 (by decide),
      show (284 : Nat) = 236 + 48 from rfl, stepL 236 48 (by decide),
      show (236 : Nat) = 220 + 16 from rfl, stepL 220 16 (by decide),
      show (220 : Nat) = 172 + 48 from rfl, stepL 172 48 (by decide),
      show (172 : Nat) = 156 + 16 from rfl, stepL 156 16 (by decide),
      show (156 : Nat) = 116 + 40 from rfl, stepL 116 40 (by decide),
      show (116 : Nat) = 108 + 8 from rfl, stepL 108 8 (by decide),
      show (108 : Nat) = 92 + 16 from rfl, stepL 92 16 (by decide),
      show (92 : Nat) = 44 + 48 from rfl, stepL 44 48 (by decide),
      show (44 : Nat) = 2 + 42 from rfl, stepL 2 42 (by decide)]

private theorem sep_fin_a1 (cLo c12 c4 s0 s8 s176 s368 s432 s464 s624 s688 s880 s944 s1136 s1264
    s2416 s2584 s3696 s3816 s3976 s4040 pad sv vk1 vk2 sg ro rDom : Mem 32 → Prop) :
    ((cLo ⋆ (c12 ⋆ c4)) ⋆
      (s0 ⋆ s8 ⋆ s176 ⋆ s368 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆ s1264 ⋆ s2416 ⋆
        s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv)) ⋆ (((vk1 ⋆ vk2) ⋆ sg) ⋆ ro ⋆ rDom) =
    c4 ⋆ s8 ⋆ s176 ⋆ s368 ⋆ s2416 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ ro ⋆
      ((cLo ⋆ c12) ⋆ s0 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆ s1264 ⋆ s2584 ⋆
        s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ rDom) := by ac_rfl

private theorem sep_fin_a1_regrp (W a b c d e : Mem 32 → Prop) :
    W ⋆ ((a ⋆ b) ⋆ c) ⋆ d ⋆ e = W ⋆ (((a ⋆ b) ⋆ c) ⋆ d ⋆ e) := by ac_rfl

private theorem sep_fin_a34 (a b c d e f g : Mem 32 → Prop) :
    a ⋆ b ⋆ c ⋆ d ⋆ e ⋆ f ⋆ g = a ⋆ b ⋆ c ⋆ d ⋆ f ⋆ (e ⋆ g) := by ac_rfl

private theorem sep_fin_st_out (a b c d e : Mem 32 → Prop) :
    a ⋆ b ⋆ c ⋆ d ⋆ e = (a ⋆ b) ⋆ c ⋆ d ⋆ e := by ac_rfl

private theorem sep_fin_st_un (a b c d : Mem 32 → Prop) :
    a ⋆ b ⋆ c ⋆ d = (a ⋆ b) ⋆ c ⋆ d := by ac_rfl

private theorem sep_fin_a1_out (c4 s8 pk ex r368 s400 s24 sv vk1 vk2 sg ro cLo c12 s0 s432 s464
    s624 s688 s880 s944 s1136 s1264 s2584 s3696 s3816 s3976 s4040 pad rDom : Mem 32 → Prop) :
    c4 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s24 ⋆ sv ⋆ vk1 ⋆ vk2 ⋆ sg ⋆ ro ⋆
      ((cLo ⋆ c12) ⋆ s0 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆ s1264 ⋆ s2584 ⋆
        s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ rDom) =
    (cLo ⋆ (c12 ⋆ c4) ⋆ s0 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆
      s1136 ⋆ s1264 ⋆ s24 ⋆ s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv) ⋆
      ((vk1 ⋆ vk2) ⋆ sg) ⋆ ro ⋆ rDom := by ac_rfl

private theorem sep_fin_a2_in (cLo c16 s0 s8 pk ex r368 s400 s432 s464 s624 s688 s880 s944 s1136
    s1264 s24 s2584 s3696 s3816 s3976 s4040 pad sv msg fr : Mem 32 → Prop) :
    (cLo ⋆ c16 ⋆ s0 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆
      s1136 ⋆ s1264 ⋆ s24 ⋆ s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv) ⋆ msg ⋆ fr =
    c16 ⋆ s8 ⋆ s24 ⋆ msg ⋆
      (cLo ⋆ s0 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆ s1264 ⋆
        s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv ⋆ fr) := by ac_rfl

private theorem sep_fin_a2_out (c16 s8 s24 msg cLo s0 pk ex r368 s400 s432 s464 s624 s688 s880 s944
    s1136 s1264 s2584 s3696 s3816 s3976 s4040 pad sv fr : Mem 32 → Prop) :
    c16 ⋆ s8 ⋆ s24 ⋆ msg ⋆
      (cLo ⋆ s0 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆ s1264 ⋆
        s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv ⋆ fr) =
    (cLo ⋆ c16 ⋆ s0 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆
      s1264 ⋆ s24 ⋆ s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv) ⋆ msg ⋆ fr := by ac_rfl

private theorem sep_fin_a3_in (cLo c16 s0 s8 pk ex r368 s400 s432 s464 s624 s688 s880 s944 s1136
    s1264 s24 s2584 s3696 s3816 s3976 s4040 pad sv fr : Mem 32 → Prop) :
    (cLo ⋆ c16 ⋆ s0 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s624 ⋆ s688 ⋆ s880 ⋆ s944 ⋆ s1136 ⋆
      s1264 ⋆ s24 ⋆ s2584 ⋆ s3696 ⋆ s3816 ⋆ s3976 ⋆ s4040 ⋆ pad ⋆ sv) ⋆ fr =
    c16 ⋆ s24 ⋆ s624 ⋆ s880 ⋆ s1136 ⋆ s3976 ⋆
      (cLo ⋆ s0 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s688 ⋆ s944 ⋆ s1264 ⋆ s2584 ⋆ s3696 ⋆
        s3816 ⋆ s4040 ⋆ pad ⋆ sv ⋆ fr) := by ac_rfl

private theorem sep_fin_a4_out (c16 s24 h1 h2 h3 s1136 cLo s0 s8 pk ex r368 s400 s432 s464 s688
    s944 s1264 s2584 s3696 s3816 s4040 pad sv fr : Mem 32 → Prop) :
    c16 ⋆ s24 ⋆ h1 ⋆ h2 ⋆ h3 ⋆ (s1136 ⋆
      (cLo ⋆ s0 ⋆ s8 ⋆ pk ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ s688 ⋆ s944 ⋆ s1264 ⋆ s2584 ⋆ s3696 ⋆
        s3816 ⋆ s4040 ⋆ pad ⋆ sv ⋆ fr)) =
    ((cLo ⋆ c16) ⋆ ((s0 ⋆ s8) ⋆ pk) ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ (h1 ⋆ s688) ⋆ (h2 ⋆ s944) ⋆
      (s1136 ⋆ s1264) ⋆ (s24 ⋆ s2584) ⋆ s3696 ⋆ s3816 ⋆ h3 ⋆ s4040 ⋆ pad ⋆ sv) ⋆ fr := by ac_rfl

private theorem sep_fin_bc_in (c lo ex r368 s400 s432 s464 aN bN tA tB s3696 s3816 hB s4040 pad sv
    pO ro1 ro2 ro3 ro4 ro5 fr : Mem 32 → Prop) :
    (c ⋆ lo ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ s3696 ⋆ s3816 ⋆ hB ⋆ s4040 ⋆
      pad ⋆ sv) ⋆ pO ⋆ ro1 ⋆ ro2 ⋆ ro3 ⋆ ro4 ⋆ ro5 ⋆ fr =
    c ⋆ lo ⋆ ex ⋆ r368 ⋆ s400 ⋆ s432 ⋆ s464 ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ s3696 ⋆ s3816 ⋆ hB ⋆ s4040 ⋆
      ro1 ⋆ ro2 ⋆ ro3 ⋆ ro4 ⋆ ro5 ⋆ (pad ⋆ sv ⋆ pO ⋆ fr) := by ac_rfl

private theorem sep_fin_bc_out (c lo aN bN tA tB q r e ro1 ro2 ro3 ro4 ro5 pad sv pO fr :
    Mem 32 → Prop) :
    c ⋆ lo ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ q ⋆ r ⋆ e ⋆ ro1 ⋆ ro2 ⋆ ro3 ⋆ ro4 ⋆ ro5 ⋆ (pad ⋆ sv ⋆ pO ⋆ fr) =
    (c ⋆ lo ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ q ⋆ r ⋆ e ⋆ pad ⋆ sv ⋆ pO) ⋆
      ro1 ⋆ ro2 ⋆ ro3 ⋆ ro4 ⋆ ro5 ⋆ fr := by
  ac_rfl

private theorem sep_fin_st_in (c lo aN bN tA tB q r e pad sv pO ro1 fr : Mem 32 → Prop) :
    (c ⋆ lo ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ q ⋆ r ⋆ e ⋆ pad ⋆ sv ⋆ pO) ⋆ ro1 ⋆ fr =
    c ⋆ lo ⋆ aN ⋆ bN ⋆ tA ⋆ tB ⋆ q ⋆ r ⋆ e ⋆ pad ⋆ sv ⋆ pO ⋆ ro1 ⋆ fr := by ac_rfl

public section

/-! ## 2. Zero-Assumption `Sha512CompressBlocksContract` Instantiation -/

private theorem vrCombohashPrefixWritesAux_eq :
    ∀ (fuel : Nat) (bs : List UInt8),
      CombohashDriver.combohashPrefixWritesAux fuel bs = vrCombohashPrefixWritesAux fuel bs
  | 0, _ => rfl
  | fuel + 1, bs => by
    unfold CombohashDriver.combohashPrefixWritesAux vrCombohashPrefixWritesAux
    dsimp only; split
    · rfl
    · rw [vrCombohashPrefixWritesAux_eq fuel]; rfl

/-- **Zero-Assumption Concrete Instantiation of `Sha512CompressBlocksContract env`:**
Directly discharges `VerifyRawPrep`'s `COMBOHASH` block-DMA contract from
`Boot0Ed25519CombohashDrivers.bao1xBoot0_combohash_sha512_compress_blocks_reads`, certifying both
the exact 4-block-chunked DMA write sequence and that all poll reads target `0x4002_b00c`. -/
theorem sha512CompressBlocksContract_concrete (env : MmioEnv 32) :
    Sha512CompressBlocksContract env :=
  ⟨fun st frame spBase srcPtr ra nBlocks stackW srcBytes
      hLay hLive hPc hSp hA0 hA1 hA2 hRa hRaAl hNPos hSpAl hSpSr hSrcAl hSrcNW hSrcLen hMem => by
    have hRes := bao1xBoot0_combohash_sha512_compress_blocks_reads env st frame spBase srcPtr
      ra nBlocks stackW srcBytes hLay hLive hPc hSp hA0 hA1 hA2 hRa hRaAl hNPos hSpAl hSpSr
      hSrcAl hSrcNW hSrcLen hMem
    simpa only [CombohashDriver.combohashPrefixWrites, vrCombohashPrefixWrites,
      vrCombohashPrefixWritesAux_eq, CombohashDriver.COMBOHASH_SFR_OPT2,
      show CombohashDriver.COMBOHASH_SFR_FR = 0x4002_b00c#32 by decide] using hRes⟩

end

/-! ## 3. Phase-Carved `VerifyingKey::verify_raw` Composition (`0x6001_2cfe..0x6001_3802`) -/

private theorem vr_carve_dom_and_det (dmem mRest mOutRest : Mem 32)
    (spCal pOut vkPtr sigPtr : BitVec 32)
    (wAll0 outInit axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (frame : Mem 32 → Prop)
    (hLay : Bao1xMmioMemLayout dmem)
    (hSpSr : InSramSpan spCal (4 * (808 + 1048)))
    (hVkNW : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hSigSr : InSramSpan sigPtr 64)
    (hRest : (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) mRest)
    (hOutRestDef : ((CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest) mOutRest)
    (hStOutRest : ((CryptoRegionV2.word spCal 1856 wAll0).asSep ⋆ Eq mOutRest) dmem) :
    ∃ mRestDom : Mem 32,
      ((VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep) ⋆
        (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ Eq mRestDom) mOutRest ∧
      (∀ x y,
        ((VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
          (CryptoRegionV2.byte sigPtr 64 sigB).asSep) ⋆
          (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ Eq mRestDom) x →
        ((VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
          (CryptoRegionV2.byte sigPtr 64 sigB).asSep) ⋆
          (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ Eq mRestDom) y →
        x = y) := by
  have hAllNW := inSramSpan_noWrap hSpSr
  have hSigNW := inSramSpan_noWrap hSigSr
  have hOR1 : ((VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep) ⋆
      ((CryptoRegionV2.word pOut 8 outInit).asSep ⋆ frame)) mOutRest := by
    have h1 : ((CryptoRegionV2.word pOut 8 outInit).asSep ⋆
        (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
         (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame)) mOutRest :=
      sep_reattach_rest hOutRestDef hRest
    exact sep_ac (by ac_rfl) h1
  rw [LeanQbe.T.sep_iff] at hOR1
  rcases hOR1 with ⟨mVS, mFr0, huVS, hiVS, hVS, _⟩
  have hVkSig : ((CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
      (CryptoRegionV2.word (vkPtr + 32#32) 40 (extPack40 axW ayW azW atW)).asSep ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep) mVS := by
    unfold VerifyingKeyRegion at hVS
    rw [extPointRegion_eq_pack40] at hVS
    exact sep_ac (by ac_rfl) hVS
  have hFrAg : ∀ i < 32,
      mFr0.get? (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF + BitVec.ofNat 32 i) =
      dmem.get?
        (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF + BitVec.ofNat 32 i) := by
    intro i hi
    have hDomOff : (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat =
        0x6001_4624 := by decide
    have hSBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
    have hORAg : dmem.get?
        (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF + BitVec.ofNat 32 i) =
        mOutRest.get?
          (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF + BitVec.ofNat 32 i) :=
      sep_word_get?_out (by decide) hStOutRest
        (disjoint_sub_ge_fin (by omega) (by omega)
          (Or.inr (by have := hSpSr.1; omega)) hi)
    rw [hORAg]
    have hVS' : ((CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
        ((CryptoRegionV2.word (vkPtr + 32#32) 40 (extPack40 axW ayW azW atW)).asSep ⋆
         ((CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ Eq mFr0))) mOutRest := by
      have hTmp : (((CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆
          (CryptoRegionV2.word (vkPtr + 32#32) 40 (extPack40 axW ayW azW atW)).asSep ⋆
          (CryptoRegionV2.byte sigPtr 64 sigB).asSep) ⋆ Eq mFr0) mOutRest := by
        rw [LeanQbe.T.sep_iff]; exact ⟨mVS, mFr0, huVS, hiVS, hVkSig, rfl⟩
      exact sep_ac (by ac_rfl) hTmp
    rw [LeanQbe.T.sep_iff] at hVS'; rcases hVS' with ⟨ma, mb, hua, hia, ha, hb⟩
    rw [LeanQbe.T.sep_iff] at hb; rcases hb with ⟨mc, md, hub, hib, hc, hd⟩
    have g1 : mOutRest.get? _ = mb.get? _ := sep_byte_get?_out (base := vkPtr) (n := 32)
      (by decide) (by rw [LeanQbe.T.sep_iff]; exact ⟨ma, mb, hua, hia, ha, rfl⟩)
      (disjoint_sub_ge_fin (a1 := vkPtr) (n1 := 32)
        (a2 := BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF) (n2 := 32)
        (by omega) (by omega)
        (by rcases hVkDom with hL | hR
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)) hi)
    have g2 : mb.get? _ = md.get? _ := sep_word_get?_out (base := vkPtr + 32#32) (n := 40)
      (by decide) (by rw [LeanQbe.T.sep_iff]; exact ⟨mc, md, hub, hib, hc, rfl⟩)
      (disjoint_sub_ge_fin (a1 := vkPtr + 32#32) (n1 := 160)
        (a2 := BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF) (n2 := 32)
        (by rw [bv32_add_ofNat_toNat_vr (by omega)]; omega) (by omega)
        (by rw [bv32_add_ofNat_toNat_vr (by omega)]
            rcases hVkDom with hL | hR
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)) hi)
    have g3 : md.get? _ = mFr0.get? _ := sep_byte_get?_out (base := sigPtr) (n := 64)
      (by decide) hd
      (disjoint_sub_ge_fin (a1 := sigPtr) (n1 := 64)
        (a2 := BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF) (n2 := 32)
        (by omega) (by omega) (Or.inr (by have := hSigSr.1; omega)) hi)
    rw [g1, g2, g3]
  obtain ⟨mRestDom, hCarveDom, _⟩ :=
    carve_rodata_fin dmem mFr0 RODATA_ED25519PH_DOM_OFF 32 hLay (by decide) hFrAg
  refine ⟨mRestDom, sep_carve_rest ?_ hCarveDom, fun x y hx hy => ?_⟩
  · rw [LeanQbe.T.sep_iff]; exact ⟨mVS, mFr0, huVS, hiVS, hVS, rfl⟩
  · have detP : ∀ {A B : Mem 32 → Prop}, (∀ a b, A a → A b → a = b) →
        (∀ a b, B a → B b → a = b) → ∀ a b, (A ⋆ B) a → (A ⋆ B) b → a = b := by
      intro A B hA hB a b ha hb; rw [LeanQbe.T.sep_iff] at ha hb
      rcases ha with ⟨a1, a2, hua, _, hAa, hBa⟩; rcases hb with ⟨b1, b2, hub, _, hAb, hBb⟩
      rw [← hua, ← hub, hA a1 b1 hAa hAb, hB a2 b2 hBa hBb]
    have detE : ∀ m : Mem 32, ∀ a b, Eq m a → Eq m b → a = b :=
      fun _ _ _ h1 h2 => h1.symm.trans h2
    unfold VerifyingKeyRegion at hx hy; rw [extPointRegion_eq_pack40] at hx hy
    exact detP (detP (detP (detP (detE _) (detE _)) (detE _)) (detE _)) (detE _) x y hx hy

private theorem vr_seg_a_readonly_msg (env : MmioEnv 32)
    (st : MmioState 32) (mRest : Mem 32)
    (spCal pOut vkPtr sigPtr msgPtr ra : BitVec 32) (prehashed : Bool)
    (calW stkW outInit axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (msg : List UInt8) (frame : Mem 32 → Prop)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hMsgMem : MemReadsBytes st.mach.data.dmem msgPtr msg)
    (hLive : CombohashDriver.CombohashDoneLiveness env)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (808 + 1048)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = vkPtr)
    (hA2 : st.mach.data.regs.get .a2 = sigPtr)
    (hA3 : st.mach.data.regs.get .a3 = if prehashed then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = msgPtr)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSr : InSramSpan spCal (4 * (808 + 1048)))
    (hOutSr : InSramSpan pOut 32)
    (hVkNW : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hSigSr : InSramSpan sigPtr 64)
    (hMsgLt : msg.length < 2 ^ 32) (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hMsgDisjSt : msg.length = 0 ∨ spCal.toNat + 4 * (808 + 1048) ≤ msgPtr.toNat ∨
      msgPtr.toNat + msg.length ≤ spCal.toNat)
    (hRemAl : 128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0)
    (hRest : (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) mRest)
    (hMem : let spF := spCal + BitVec.ofNat 32 (4 * 808)
      st.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal 808 calW).asSep ⋆ (CryptoRegionV2.word spF 1048 stkW).asSep) ⋆
        (CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest) :
    let spF := spCal + BitVec.ofNat 32 (4 * 808)
    let rf0 := st.mach.data.regs
    let svW : Nat → BitVec 32 := fun i =>
      match i with
      | 0 => rf0.get .s11 | 1 => rf0.get .s10 | 2 => rf0.get .s9 | 3 => rf0.get .s8
      | 4 => rf0.get .s7 | 5 => rf0.get .s6 | 6 => rf0.get .s5 | 7 => rf0.get .s4
      | 8 => rf0.get .s3 | 9 => rf0.get .s2 | 10 => rf0.get .s1 | 11 => rf0.get .s0
      | 12 => ra | _ => stkW (1035 + i)
    ∃ (k : Nat) (sA : MmioState 32)
      (calWA lo0W s1136G s2416G hW : Nat → BitVec 32) (aNaf0 bNaf0 : Nat → UInt8)
      (pfxRd pfxWr : List (MmioEvent 32)),
      Boot0Steps env k st sA ∧ sA.mmioLog = (pfxRd ++ pfxWr) ++ st.mmioLog ∧
      pfxRd = ((List.range 16).map fun j =>
        MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32).reverse ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = 0x4002_b00c#32) ∧
      countOpt2Ifstart pfxWr = 1 ∧
      HasOrderedMmio (pfxRd ++ pfxWr)
        (vrSha512StreamWrites prehashed ((List.range 32).map sigB) ((List.range 32).map pkB) msg ++
         (List.range 16).map fun j =>
           MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32) ∧
      sA.mach.pc = pc64 0x6001311a#32 ∧ sA.mach.data.regs.get .sp = spF ∧
      sA.mach.data.regs.get .s1 = spF + 3976#32 ∧ sA.mach.data.regs.get .s2 = pOut ∧
      sA.mach.data.regs.get .s7 = spF + 2416#32 ∧ Bao1xMmioMemLayout sA.mach.data.dmem ∧
      (sA.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal 808 calWA).asSep ⋆
         (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
         ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
         (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
         (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
         (CryptoRegionV2.byte (spF + 432#32) 32 (wordBytes (fun i => stkW (108 + i)))).asSep ⋆
         (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 s1136G).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 s2416G).asSep ⋆
         (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
         (CryptoRegionV2.byte (spF + 3976#32) 64 (wordBytes hW)).asSep ⋆
         (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep) ⋆
        (CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest) := by
  intro spF rf0 svW
  have hAllNW := inSramSpan_noWrap hSpSr
  have hOutNW := inSramSpan_noWrap hOutSr
  have hSigNW := inSramSpan_noWrap hSigSr
  have hCalNW : spCal.toNat + 4 * 808 < 2 ^ 32 := by omega
  have hSpFTo : spF.toNat = spCal.toNat + 4 * 808 := bv32_add_ofNat_toNat_vr hCalNW
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSr : InSramSpan spF 4192 := inSramSpan_sub_vr hSpSr (by decide)
  have hSpFNW := inSramSpan_noWrap hSpFSr
  have hCalOff : spCal + BitVec.ofNat 32 (4 * 792) = spF + (-64#32) := by
    dsimp only [spF]; rw [BitVec.add_assoc]; apply congrArg (spCal + ·); decide
  have hCal16Al : (spF + (-64#32)).toNat % 4 = 0 := by
    rw [← hCalOff]; exact bv32_al_off_vr hSpSr hSpAl (by decide) (by decide)
  have hCal16Sr : InSramSpan (spF + (-64#32)) 64 := by
    rw [← hCalOff]; exact inSramSpan_sub_vr hSpSr (by decide)
  have hCal4Off : (spF + (-64#32)) + 48#32 = spF + (-16#32) := by rw [BitVec.add_assoc]; rfl
  have hCal4Al : (spF + (-16#32)).toNat % 4 = 0 := by
    rw [← hCal4Off]; exact bv32_al_off_vr hCal16Sr hCal16Al (by decide) (by decide)
  have hCal4Sr : InSramSpan (spF + (-16#32)) 16 := by
    rw [← hCal4Off]; exact inSramSpan_sub_vr hCal16Sr (off := 48) (len := 16) (by decide)
  have hSpEq : spCal + BitVec.ofNat 32 (4 * (808 + 1048)) = spF + 4192#32 := by
    dsimp only [spF]; rw [BitVec.add_assoc]; apply congrArg (spCal + ·); decide
  have hCalSplit : (CryptoRegionV2.word spCal 808 calW).asSep =
      (CryptoRegionV2.word spCal 792 calW).asSep ⋆
      ((CryptoRegionV2.word (spF + (-64#32)) 12 (fun i => calW (792 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + (-16#32)) 4 (fun i => calW (804 + i))).asSep) := by
    have h1 := wordRegionV2_split_at spCal 792 16 calW (by decide)
    rw [show 792 + 16 = 808 from rfl, hCalOff] at h1
    have h2 := wordRegionV2_split_at (spF + (-64#32)) 12 4 (fun i => calW (792 + i)) (by decide)
    rw [show 12 + 4 = 16 from rfl, show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl, hCal4Off] at h2
    rw [h1, h2, wordRegionV2_congr (spF + (-16#32)) 4 (fun i => calW (792 + (12 + i)))
      (fun i => calW (804 + i)) (fun _ _ => congrArg calW (by omega))]
  -- Extract `mOutRest = mOut ∪ mRest` (complement of the 1856-word stack) and `mFrame`
  have hWStGlue : ∃ wAll, (CryptoRegionV2.word spCal 808 calW).asSep ⋆
      (CryptoRegionV2.word spF 1048 stkW).asSep =
      (CryptoRegionV2.word spCal 1856 wAll).asSep :=
    glue_word_fin spCal 808 1048 calW stkW (by decide)
  obtain ⟨wAll0, hWAll0⟩ := hWStGlue
  have hOutRestEx : ∃ mOutRest : Mem 32,
      ((CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest) mOutRest ∧
      ((CryptoRegionV2.word spCal 1856 wAll0).asSep ⋆ Eq mOutRest) st.mach.data.dmem := by
    dsimp only at hMem; rw [hWAll0] at hMem
    have hm : ((CryptoRegionV2.word spCal 1856 wAll0).asSep ⋆
        ((CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest)) st.mach.data.dmem :=
      sep_ac (by ac_rfl) hMem
    rw [LeanQbe.T.sep_iff] at hm
    rcases hm with ⟨mW, mOR, hu, hi, hW, hOR⟩
    exact ⟨mOR, hOR, by rw [LeanQbe.T.sep_iff]; exact ⟨mW, mOR, hu, hi, hW, rfl⟩⟩
  obtain ⟨mOutRest, hOutRestDef, hStOutRest⟩ := hOutRestEx
  -- Carve `vk`, `sig`, and `RODATA_ED25519PH_DOM_OFF` out of `mOutRest` for Phase 1
  obtain ⟨mRestDom, hDomSplit, hDomDet⟩ :=
    vr_carve_dom_and_det st.mach.data.dmem mRest mOutRest spCal pOut vkPtr sigPtr
      wAll0 outInit axW ayW azW atW pkB sigB frame hLay hSpSr hVkNW hVkDom hSigSr
      hRest hOutRestDef hStOutRest
  -- Phase 1 (`vr_seg_a1_init`, `0x6001_2cfe..0x6001_2e06`)
  let cc := sha512CompressBlocksContract_concrete env
  let frA1 :=
    ((CryptoRegionV2.word spCal 792 calW).asSep ⋆
     (CryptoRegionV2.word (spF + (-64#32)) 12 (fun i => calW (792 + i))).asSep) ⋆
    (CryptoRegionV2.word spF 2 stkW).asSep ⋆
    (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 624#32) 16 (fun i => stkW (156 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 880#32) 16 (fun i => stkW (220 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 32 (fun i => stkW (284 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3976#32) 16 (fun i => stkW (994 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆ Eq mRestDom
  have hMA1In : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + (-16#32)) 4 (fun i => calW (804 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 8#32) 42 (fun i => stkW (2 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 176#32) 48 (fun i => stkW (44 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 368#32) 16 (fun i => stkW (92 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 42 (fun i => stkW (604 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 (fun i => stkW (1035 + i))).asSep ⋆
      (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆ ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
      (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ frA1 := by
    have h1 : (((CryptoRegionV2.word spCal 808 calW).asSep ⋆
        (CryptoRegionV2.word spF 1048 stkW).asSep) ⋆
        ((VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
          (CryptoRegionV2.byte sigPtr 64 sigB).asSep) ⋆
          (CryptoRegionV2.rodata RODATA_ED25519PH_DOM_OFF 32).asSep ⋆ Eq mRestDom))
        st.mach.data.dmem := by
      have hSt' := hStOutRest; rw [← hWAll0] at hSt'
      exact sep_reattach_rest hSt' hDomSplit
    rw [hCalSplit, split_stk1048_fin spF stkW] at h1
    unfold VerifyingKeyRegion at h1
    exact sep_rw (sep_fin_a1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) h1
  obtain ⟨k1, s1, cal4_1, hB1, hL1, hP1, hSp1, hS2_1, hS3_1, hS4_1, hS6_1, hS7_1, hLy1, hM1⟩ :=
    vr_seg_a1_init env (frame := frA1) hLay hPc (hSp.trans hSpEq) hA0 hA1 hA2 hA3 hA4 hA5 hRa
      hSpFAl hSpFSr hCal4Al hCal4Sr hVkNW hSigNW hMA1In
  obtain ⟨cal16_1, hC16_1⟩ := glue_word_fin (spF + (-64#32)) 12 4
    (fun i => calW (792 + i)) cal4_1 (by decide)
  rw [show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl, hCal4Off] at hC16_1
  -- Re-glue `vk, sig, rodata_dom, mRestDom` back to `Eq mOutRest`!
  let RL := (List.range 32).map sigB
  let pkL := (List.range 32).map pkB
  let pos0 := if prehashed then 98 else 64
  let buf0 : Nat → UInt8 := fun i =>
    if i < pos0 then (vrSha512Prefix prehashed RL pkL).getD i 0 else 0
  let pad7 := stkW 611
  let tail7 : Nat → UInt8 := fun i => wordBytes (fun j => stkW (604 + j)) (161 + i)
  have hM1Rest : s1.mach.data.dmem =⋆
      ((CryptoRegionV2.word spCal 792 calW).asSep ⋆
       (CryptoRegionV2.word (spF + (-64#32)) 16 cal16_1).asSep ⋆
       (CryptoRegionV2.word spF 2 stkW).asSep ⋆
       vrSha512StateSep (spF + 8#32) 0 pad7 buf0 pos0 tail7 ⋆
       (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
       ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
       (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
       (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 624#32) 16 (fun i => stkW (156 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 880#32) 16 (fun i => stkW (220 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 1136#32) 32 (fun i => stkW (284 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
       vrSha512StateSep (spF + 2416#32) 0 pad7 buf0 pos0 tail7 ⋆
       (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 3976#32) 16 (fun i => stkW (994 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep) ⋆ Eq mOutRest := by
    have h1 := sep_rw (sep_fin_a1_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      hM1
    rw [hC16_1] at h1
    have h1' := sep_rw (sep_fin_a1_regrp _ _ _ _ _ _) h1
    rw [LeanQbe.T.sep_iff] at h1' ⊢
    rcases h1' with ⟨mW, mR, hu, hi, hW, hR⟩
    exact ⟨mW, mOutRest, by rw [← hDomDet mR mOutRest hR hDomSplit]; exact hu,
      by rw [← hDomDet mR mOutRest hR hDomSplit]; exact hi, hW, rfl⟩
  -- Phase 2 (`vr_seg_a2_update`, `0x6001_2e06..0x6001_2eee`): carve ONLY `msgPtr` out of `mOutRest`
  have hMsgCarve : ∃ mRestMsg : Mem 32,
      ((CryptoRegionV2.byte msgPtr msg.length (fun i => msg.getD i 0)).asSep ⋆ Eq mRestMsg)
        mOutRest := by
    obtain ⟨restM, hCM, _⟩ := carve_byte_fin mOutRest msgPtr msg.length (fun i => msg.getD i 0)
      (by omega) (fun i hi => by
        rcases hMsgDisjSt with h0 | hDisj
        · omega
        · rw [← sep_word_get?_out (base := spCal) (n := 1856) (by decide) hStOutRest
            (disjoint_sub_ge_fin (a1 := spCal) (n1 := 4 * 1856) (a2 := msgPtr) (n2 := msg.length)
              (by omega) (by omega) hDisj hi)]
          exact loadInt1_get?_fin (hMsgMem i hi))
    exact ⟨restM, hCM⟩
  obtain ⟨mRestMsg, hMsgSplit⟩ := hMsgCarve
  let frA2 :=
    (CryptoRegionV2.word spCal 792 calW).asSep ⋆
    (CryptoRegionV2.word spF 2 stkW).asSep ⋆
    (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
    ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
    (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
    (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 624#32) 16 (fun i => stkW (156 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 880#32) 16 (fun i => stkW (220 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1136#32) 32 (fun i => stkW (284 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3976#32) 16 (fun i => stkW (994 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆ Eq mRestMsg
  obtain ⟨k2, s2, cal16_2, bufF, pfxU, hB2, hL2, hOrdU, hRdsU, hNoOU, hP2, hSp2, hS2_2, hS3_2,
    hS7_2, hLy2, hBufF, hM2⟩ :=
    vr_seg_a2_update env cc (frame := frA2) (R := RL) (pk := pkL) (msg := msg)
      hLy1 hLive (by simp [RL]) (by simp [pkL]) hMsgLt hMsgNW hRemAl hP1 hSp1 hS2_1 hS3_1 hS4_1
      hS6_1 hS7_1 hSpFAl hSpFSr hCal16Al hCal16Sr
      (sep_rw (sep_fin_a2_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        (sep_carve_rest hM1Rest hMsgSplit))
  have hM2Rest : s2.mach.data.dmem =⋆
      ((CryptoRegionV2.word spCal 792 calW).asSep ⋆
       (CryptoRegionV2.word (spF + (-64#32)) 16 cal16_2).asSep ⋆
       (CryptoRegionV2.word spF 2 stkW).asSep ⋆
       vrSha512StateSep (spF + 8#32) ((vrSha512Challenge prehashed RL pkL msg).length / 128)
         pad7 bufF ((vrSha512Challenge prehashed RL pkL msg).length % 128) tail7 ⋆
       (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
       ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
       (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
       (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 624#32) 16 (fun i => stkW (156 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 880#32) 16 (fun i => stkW (220 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 1136#32) 32 (fun i => stkW (284 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
       vrSha512StateSep (spF + 2416#32) ((vrSha512Challenge prehashed RL pkL msg).length / 128)
         pad7 bufF ((vrSha512Challenge prehashed RL pkL msg).length % 128) tail7 ⋆
       (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 3976#32) 16 (fun i => stkW (994 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep) ⋆ Eq mOutRest :=
    sep_uncarve_rest
      (sep_rw (sep_fin_a2_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM2) hMsgSplit
  -- Phase 3 (`vr_seg_a3_finalize` + `vr_seg_a4_digest`, `0x6001_2eee..0x6001_311a`)
  let ch := vrSha512Challenge prehashed RL pkL msg
  let frA3 :=
    (CryptoRegionV2.word spCal 792 calW).asSep ⋆
    (CryptoRegionV2.word spF 2 stkW).asSep ⋆
    vrSha512StateSep (spF + 8#32) (ch.length / 128) pad7 bufF (ch.length % 128) tail7 ⋆
    (CryptoRegionV2.byte (spF + 176#32) 32 pkB).asSep ⋆
    ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
    (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
    (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 432#32) 8 (fun i => stkW (108 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 688#32) 48 (fun i => stkW (172 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 944#32) 48 (fun i => stkW (236 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1264#32) 288 (fun i => stkW (316 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 2584#32) 278 (fun i => stkW (646 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆ Eq mOutRest
  obtain ⟨k3, s3, cal16_3, buf1, s1136', pfxF, hB3, hL3, hOrdF, hRdsF, hNoOF, hP3, hSp3, hS2_3,
    hS7_3, hLy3, hM3⟩ :=
    vr_seg_a3_finalize env cc (frame := frA3) (R := RL) (pk := pkL) (msg := msg)
      hLy2 hLive (by simp [RL]) (by simp [pkL]) hMsgLt hP2 hSp2 hS2_2 hS3_2 hS7_2 hSpFAl hSpFSr
      hCal16Al hCal16Sr hBufF
      (by rw [wordRegionV2_eq_byteRegionV2 (spF + 624#32) 16,
              wordRegionV2_eq_byteRegionV2 (spF + 880#32) 16,
              wordRegionV2_eq_byteRegionV2 (spF + 1136#32) 32,
              wordRegionV2_eq_byteRegionV2 (spF + 3976#32) 16] at hM2Rest
          exact sep_rw (sep_fin_a3_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM2Rest)
  let frA4 := (CryptoRegionV2.byte (spF + 1136#32) 128 s1136').asSep ⋆ frA3
  obtain ⟨k4, s4, cal16_4, hW, pfxR, hB4, hL4, hPfxREq, hOrdR, hP4, hSp4, hS1_4, hS2_4, hS7_4,
    hLy4, hM4⟩ :=
    vr_seg_a4_digest env (frame := frA4) hLy3 hP3 hSp3 hS2_3 hS7_3 hSpFAl hSpFSr hCal16Al hCal16Sr
      (sep_rw (sep_fin_a34 _ _ _ _ _ _ _) hM3)
  -- Glue Segment A outputs into exact Segments B + C regions + restore `(word pOut 8 ⋆ Eq mRest)`
  obtain ⟨calWA, hGCal⟩ := glue_word_fin spCal 792 16 calW cal16_4 (by decide)
  rw [show 792 + 16 = 808 from rfl, hCalOff] at hGCal
  let s8W' := leBytesToWord (vrSha512Bytes (ch.length / 128) pad7 bufF (ch.length % 128) tail7)
  let s2416W' := leBytesToWord (vrSha512Bytes (ch.length / 128) pad7 buf1 0 tail7)
  obtain ⟨lo44W, hGLo44⟩ := glue_word_fin spF 2 42 stkW s8W' (by decide)
  rw [show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl] at hGLo44
  obtain ⟨lo0W, hGLo0⟩ := glue_word_fin spF 44 8 lo44W (leBytesToWord pkB) (by decide)
  rw [show BitVec.ofNat 32 (4 * 44) = 176#32 from rfl,
      wordRegionV2_leBytesToWord_eq_byte (spF + 176#32) 8 pkB] at hGLo0
  obtain ⟨aNaf0, hG624⟩ := glue_byte_fin (spF + 624#32) 64 192 (wordBytes hW)
    (wordBytes (fun i => stkW (172 + i))) (by decide)
  rw [BitVec.add_assoc spF 624#32,
      show (624#32 : BitVec 32) + BitVec.ofNat 32 64 = 688#32 by decide] at hG624
  obtain ⟨bNaf0, hG880⟩ := glue_byte_fin (spF + 880#32) 64 192 (wordBytes hW)
    (wordBytes (fun i => stkW (236 + i))) (by decide)
  rw [BitVec.add_assoc spF 880#32,
      show (880#32 : BitVec 32) + BitVec.ofNat 32 64 = 944#32 by decide] at hG880
  obtain ⟨s1136G, hG1136⟩ := glue_word_fin (spF + 1136#32) 32 288 (leBytesToWord s1136')
    (fun i => stkW (316 + i)) (by decide)
  rw [BitVec.add_assoc spF 1136#32,
      show (1136#32 : BitVec 32) + BitVec.ofNat 32 (4 * 32) = 1264#32 by decide] at hG1136
  obtain ⟨s2416G, hG2416⟩ := glue_word_fin (spF + 2416#32) 42 278 s2416W'
    (fun i => stkW (646 + i)) (by decide)
  rw [BitVec.add_assoc spF 2416#32,
      show (2416#32 : BitVec 32) + BitVec.ofNat 32 (4 * 42) = 2584#32 by decide] at hG2416
  let pfxWr := pfxF ++ pfxU ++ [.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32]
  have hLogAll : s4.mmioLog = (pfxR ++ pfxWr) ++ st.mmioLog := by
    rw [hL4, hL3, hL2, hL1]; dsimp only [pfxWr]; simp [List.append_assoc]
  have hRdsWr : ∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = 0x4002_b00c#32 := by
    intro a v w hm; dsimp only [pfxWr] at hm
    rcases List.mem_append.mp hm with hFU | hW0
    · exact (List.mem_append.mp hFU).elim (hRdsF a v w) (hRdsU a v w)
    · simp only [List.mem_singleton] at hW0; cases hW0
  have hOpt2Wr : countOpt2Ifstart pfxWr = 1 := by
    dsimp only [pfxWr]
    rw [countOpt2Ifstart_append, countOpt2Ifstart_append,
        countOpt2Ifstart_eq_zero_of_not_mem hNoOF, countOpt2Ifstart_eq_zero_of_not_mem hNoOU]
    unfold countOpt2Ifstart; simp [CombohashDriver.COMBOHASH_SFR_OPT2]
  have hOrdAll : HasOrderedMmio (pfxR ++ pfxWr)
      (vrSha512StreamWrites prehashed RL pkL msg ++
       (List.range 16).map fun j =>
         MmioEvent.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) (hW j) 32) := by
    have h1 := hasOrderedMmio_join_vr (hasOrderedMmio_singleton_vr
      (.write (HW_COMBOHASH_BASE + 0x14#32) 4#32 32)) hOrdU
    have h2 := hasOrderedMmio_join_vr h1 hOrdF
    have h3 := hasOrderedMmio_join_vr h2 hOrdR
    unfold vrSha512StreamWrites; dsimp only [pfxWr]
    simpa only [List.append_assoc] using h3
  have hM4Out : s4.mach.data.dmem =⋆
      ((CryptoRegionV2.word spCal 808 calWA).asSep ⋆
       (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
       ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
       (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
       (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
       (CryptoRegionV2.byte (spF + 432#32) 32 (wordBytes (fun i => stkW (108 + i)))).asSep ⋆
       (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
       (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep ⋆
       (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep ⋆
       (CryptoRegionV2.word (spF + 1136#32) 320 s1136G).asSep ⋆
       (CryptoRegionV2.word (spF + 2416#32) 320 s2416G).asSep ⋆
       (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
       (CryptoRegionV2.byte (spF + 3976#32) 64 (wordBytes hW)).asSep ⋆
       (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep) ⋆ Eq mOutRest := by
    dsimp only [frA4, frA3] at hM4
    have hB168 : ∀ (p : BitVec 32) (b : Nat → UInt8),
        (CryptoRegionV2.byte p 168 b).asSep = (CryptoRegionV2.word p 42 (leBytesToWord b)).asSep :=
      fun p b => (wordRegionV2_leBytesToWord_eq_byte p 42 b).symm
    rw [vrSha512StateSep_eq_byte168 (spF + 8#32), vrSha512StateSep_eq_byte168 (spF + 2416#32),
        hB168 (spF + 8#32), hB168 (spF + 2416#32),
        (wordRegionV2_leBytesToWord_eq_byte (spF + 1136#32) 32 s1136').symm,
        wordRegionV2_eq_byteRegionV2 (spF + 432#32) 8,
        wordRegionV2_eq_byteRegionV2 (spF + 688#32) 48,
        wordRegionV2_eq_byteRegionV2 (spF + 944#32) 48] at hM4
    have h1 := sep_rw (sep_fin_a4_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM4
    rw [hGCal, hGLo44, hGLo0, hG624, hG880, hG1136, hG2416] at h1
    exact h1
  exact ⟨_, s4, calWA, lo0W, s1136G, s2416G, hW, aNaf0, bNaf0, pfxR, pfxWr,
    ((hB1.trans hB2).trans hB3).trans hB4, hLogAll, hPfxREq, hRdsWr, hOpt2Wr, hOrdAll,
    hP4, hSp4, hS1_4, hS2_4, hS7_4, hLy4, sep_carve_rest hM4Out hOutRestDef⟩

private theorem vr_seg_bc_straus_rodata (env : MmioEnv 32)
    (sA : MmioState 32) (mRest : Mem 32)
    (spCal pOut : BitVec 32) (calWA lo0W axW ayW azW atW s1136G s2416G hW stkW svW outInit :
      Nat → BitVec 32)
    (sigB aNaf0 bNaf0 : Nat → UInt8) (A : ExtPoint)
    (hLayA : Bao1xMmioMemLayout sA.mach.data.dmem)
    (hPA : sA.mach.pc = pc64 0x6001311a#32)
    (hSpA : sA.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * 808))
    (hS1A : sA.mach.data.regs.get .s1 = spCal + BitVec.ofNat 32 (4 * 808) + 3976#32)
    (hS2A : sA.mach.data.regs.get .s2 = pOut)
    (hS7A : sA.mach.data.regs.get .s7 = spCal + BitVec.ofNat 32 (4 * 808) + 2416#32)
    (hRaAl : (svW 12).toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSr : InSramSpan spCal (4 * (808 + 1048)))
    (hOutAl : pOut.toNat % 4 = 0) (hOutSr : InSramSpan pOut 32)
    (hBAX : Fe2625Bnd (2 ^ 26) axW) (hBAY : Fe2625Bnd (2 ^ 26) ayW)
    (hBAZ : Fe2625Bnd (2 ^ 26) azW) (hBAT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hSBnd : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < 2 ^ 255)
    (hRestRom : ∀ off len, off + len ≤ bao1xBoot0Size →
      ∀ i < len, mRest.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
        sA.mach.data.dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i))
    (hMA : let spF := spCal + BitVec.ofNat 32 (4 * 808)
      sA.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal 808 calWA).asSep ⋆
         (CryptoRegionV2.word spF 52 lo0W).asSep ⋆
         ExtPointRegion (spF + 208#32) axW ayW azW atW ⋆
         (CryptoRegionV2.word (spF + 368#32) 8 (leBytesToWord sigB)).asSep ⋆
         (CryptoRegionV2.byte (spF + 400#32) 32 (fun i => sigB (32 + i))).asSep ⋆
         (CryptoRegionV2.byte (spF + 432#32) 32 (wordBytes (fun i => stkW (108 + i)))).asSep ⋆
         (CryptoRegionV2.word (spF + 464#32) 40 (fun i => stkW (116 + i))).asSep ⋆
         (CryptoRegionV2.byte (spF + 624#32) 256 aNaf0).asSep ⋆
         (CryptoRegionV2.byte (spF + 880#32) 256 bNaf0).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 320 s1136G).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 320 s2416G).asSep ⋆
         (CryptoRegionV2.word (spF + 3696#32) 30 (fun i => stkW (924 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 3816#32) 40 (fun i => stkW (954 + i))).asSep ⋆
         (CryptoRegionV2.byte (spF + 3976#32) 64 (wordBytes hW)).asSep ⋆
         (CryptoRegionV2.word (spF + 4040#32) 24 (fun i => stkW (1010 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep) ⋆
        (CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest) :
    ∃ (k : Nat) (stF : MmioState 32) (stackW' : Nat → BitVec 32) (rCalcB : Nat → UInt8)
      (aNaf bNaf : Nat → UInt8) (i0 : Nat),
      Boot0Steps env k sA stF ∧ stF.mmioLog = sA.mmioLog ∧ stF.mach.pc = pc64 (svW 12) ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (808 + 1048)) ∧
      cal12OfRf stF.mach.data.regs =
        ⟨svW 11, svW 10, svW 9, svW 8, svW 7, svW 6, svW 5, svW 4,
         svW 3, svW 2, svW 1, svW 0⟩ ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal 1856 stackW').asSep ⋆
        (CryptoRegionV2.byte pOut 32 rCalcB).asSep ⋆ Eq mRest) ∧
      i0 < 256 ∧
      (∀ j < 256, naf5ValidDigit (aNaf j)) ∧
      nafSum aNaf = ((leBytesToNat ((List.range 64).map (wordBytes hW)) % edL : Nat) : Int) ∧
      (∀ j < 256, naf5ValidDigit (bNaf j)) ∧
      nafSum bNaf = (leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) : Int) ∧
      (∀ j, i0 < j → j < 256 → aNaf j = 0 ∧ bNaf j = 0) ∧
      (List.range 32).map rCalcB = edPointEncode
        (projAsExt (strausLoopSpec aNaf bNaf (edPointNeg A) edPointBase i0 edPointNeutral)) := by
  let spF := spCal + BitVec.ofNat 32 (4 * 808)
  have hAllNW := inSramSpan_noWrap hSpSr
  have hOutNW := inSramSpan_noWrap hOutSr
  have hCalNW : spCal.toNat + 4 * 808 < 2 ^ 32 := by omega
  have hSpFTo : spF.toNat = spCal.toNat + 4 * 808 := bv32_add_ofNat_toNat_vr hCalNW
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSr : InSramSpan spF 4192 := inSramSpan_sub_vr hSpSr (by decide)
  have hSpFNW := inSramSpan_noWrap hSpFSr
  -- Carve 5 pairwise-disjoint `.rodata` spans out of `mRest` for Segments B + C
  have hR1To : (BOOT0_START + BitVec.ofNat 32 RODATA_SCALAR29_R_OFF).toNat = 0x6001_67e8 := by
    decide
  have hR2To : (BOOT0_START + BitVec.ofNat 32 RODATA_SCALAR29_RR_OFF).toNat = 0x6001_680c := by
    decide
  have hR3To : (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF).toNat = 0x6001_6980 := by
    decide
  have hR4To : (BOOT0_START + BitVec.ofNat 32 RODATA_EDWARDS_D2_OFF).toNat = 0x6001_6858 := by
    decide
  have hR5To : (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_X_OFF).toNat = 0x6001_6880 := by
    decide
  obtain ⟨r1, hS1, hO1⟩ := carve_rodata_fin sA.mach.data.dmem mRest RODATA_SCALAR29_R_OFF 36
    hLayA (by decide) (hRestRom _ _ (by decide))
  obtain ⟨r2, hS2, hO2⟩ := carve_rodata_fin sA.mach.data.dmem r1 RODATA_SCALAR29_RR_OFF 36
    hLayA (by decide) (fun i hi => by
      rw [hO1 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi)]
      exact hRestRom _ _ (by decide) i hi)
  obtain ⟨r3, hS3, hO3⟩ := carve_rodata_fin sA.mach.data.dmem r2 RODATA_BASEPOINT_L_OFF 36
    hLayA (by decide) (fun i hi => by
      rw [hO2 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi),
          hO1 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi)]
      exact hRestRom _ _ (by decide) i hi)
  obtain ⟨r4, hS4, hO4⟩ := carve_rodata_fin sA.mach.data.dmem r3 RODATA_EDWARDS_D2_OFF 40
    hLayA (by decide) (fun i hi => by
      rw [hO3 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inr (by omega)) hi),
          hO2 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi),
          hO1 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi)]
      exact hRestRom _ _ (by decide) i hi)
  obtain ⟨r5, hS5, _⟩ := carve_rodata_fin sA.mach.data.dmem r4 RODATA_BASEPOINT_X_OFF 160
    hLayA (by decide) (fun i hi => by
      rw [hO4 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi),
          hO3 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inr (by omega)) hi),
          hO2 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi),
          hO1 _ (disjoint_sub_ge_fin (by omega) (by omega) (Or.inl (by omega)) hi)]
      exact hRestRom _ _ (by decide) i hi)
  have hMBC5 := sep_carve_rest (sep_carve_rest (sep_carve_rest (sep_carve_rest
    (sep_carve_rest hMA hS1) hS2) hS3) hS4) hS5
  -- Phase 4: Segments B + C (`0x6001_311a..0x6001_3490`, 0 MMIO events)
  let frBC := (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq r5
  have hAtA : CurveAt env sA sA 0x6001311a#32 spF (cal12OfRf sA.mach.data.regs) _ :=
    ⟨⟨0, .refl _⟩, rfl, hPA, hSpA, rfl,
      sep_rw (sep_fin_bc_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hMBC5⟩
  obtain ⟨sEnd, _, i0, calW', loW', tblA, tblB, qx0, qy0, qz0, rx0, ry0, rz0, rt0,
    ex0, ey0, ez0, et0, aNaf, bNaf, hi0, hZero, hAtEnd, hS0E, hS2E, hS6E, hS7E,
    hADig, hBDig, hASum, hBSum, hTblA, hTblB⟩ :=
    bao1xBoot0_verify_raw_scalar_naf_correct env
      (verifyRawScalarContracts_boot0 env (curveBaseContracts_concrete env)
        (completedAsExtWide_concrete env))
      808
      (by rw [verifyRawScalarContracts_boot0_cb, verifyRawScalarContracts_boot0_asExt,
              curveBaseContracts_concrete_memcpyStack, curveBaseContracts_concrete_subStack,
              completedAsExtWide_concrete_stackWords]
          decide)
      sA sA frBC spCal pOut (cal12OfRf sA.mach.data.regs) A
      calWA lo0W axW ayW azW atW (leBytesToWord sigB) (fun i => stkW (116 + i)) s1136G s2416G
      (fun i => stkW (924 + i)) (fun i => stkW (954 + i)) (fun i => stkW (1010 + i))
      (fun i => sigB (32 + i)) (wordBytes (fun i => stkW (108 + i))) aNaf0 bNaf0 (wordBytes hW)
      ⟨hSpAl, Nat.le_of_lt hCalNW⟩ hCalNW hSpFAl hSpFNW hS1A hS2A hS7A
      hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT hSBnd hAtA
  rcases hAtEnd.1 with ⟨kBC, hBBC⟩
  -- Un-carve the 5 `.rodata` spans back to `Eq mRest`, then carve `RODATA_FE2625_ONE_OFF`
  have hMEndRest : sEnd.mach.data.dmem =⋆
      ((CryptoRegionV2.word spCal 808 calW').asSep ⋆
       (CryptoRegionV2.word spF 156 loW').asSep ⋆
       (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
       (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
       (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
       (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
       ProjPointRegion (spF + 3696#32) qx0 qy0 qz0 ⋆
       ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
       ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
       (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
       (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
       (CryptoRegionV2.word pOut 8 outInit).asSep) ⋆ Eq mRest :=
    sep_uncarve_rest (sep_uncarve_rest (sep_uncarve_rest (sep_uncarve_rest (sep_uncarve_rest
      (sep_rw (sep_fin_bc_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hAtEnd.2.2.2.2.2)
      hS5) hS4) hS3) hS2) hS1
  obtain ⟨rOne, hSOne, _⟩ := carve_rodata_fin sA.mach.data.dmem mRest RODATA_FE2625_ONE_OFF 40
    hLayA (by decide) (hRestRom _ _ (by decide))
  have hMStIn : sEnd.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal 808 calW').asSep ⋆
      (CryptoRegionV2.word spF 156 loW').asSep ⋆
      (CryptoRegionV2.byte (spF + 624#32) 256 aNaf).asSep ⋆
      (CryptoRegionV2.byte (spF + 880#32) 256 bNaf).asSep ⋆
      (CryptoRegionV2.word (spF + 1136#32) 320 tblA).asSep ⋆
      (CryptoRegionV2.word (spF + 2416#32) 320 tblB).asSep ⋆
      ProjPointRegion (spF + 3696#32) qx0 qy0 qz0 ⋆
      ExtPointRegion (spF + 3816#32) rx0 ry0 rz0 rt0 ⋆
      ExtPointRegion (spF + 3976#32) ex0 ey0 ez0 et0 ⋆
      (CryptoRegionV2.word (spF + 4136#32) 1 (fun i => stkW (1034 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
      (CryptoRegionV2.byte pOut 32 (wordBytes outInit)).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆ Eq rOne := by
    have h1 := sep_carve_rest hMEndRest hSOne
    rw [wordRegionV2_eq_byteRegionV2 pOut 8 outInit] at h1
    exact sep_rw (sep_fin_st_in _ _ _ _ _ _ _ _ _ _ _ _ _ _) h1
  -- Phase 5: Straus 256-iter loop + Compress + Epilogue (`0x6001_3490..0x6001_3802`, 0 MMIO)
  obtain ⟨kSt, stF, cW', stkW', outB, hBSt, hLSt, hPcF, hSpF, hCalF, hMemF, hEnc, _⟩ :=
    bao1xBoot0_verify_raw_straus_compress_correct env (strausLoopContracts_concrete env) 808
      (by obtain ⟨h1, h2, h3, h4⟩ := strausLoopContracts_concrete_stacks env
          rw [h1, h2, h3, h4]; decide)
      sEnd (Eq rOne) spCal pOut i0 aNaf bNaf tblA tblB (edPointNeg A) edPointBase calW' loW'
      qx0 qy0 qz0 rx0 ry0 rz0 rt0 ex0 ey0 ez0 et0 (fun i => stkW (1034 + i)) svW
      (wordBytes outInit) hAtEnd.2.2.1 hAtEnd.2.2.2.1 hi0
      ((congrArg CurveCal12.s0 hAtEnd.2.2.2.2.1).trans hS0E)
      ((congrArg CurveCal12.s2 hAtEnd.2.2.2.2.1).trans hS2E)
      ((congrArg CurveCal12.s6 hAtEnd.2.2.2.2.1).trans hS6E)
      ((congrArg CurveCal12.s7 hAtEnd.2.2.2.2.1).trans hS7E)
      hRaAl ⟨hSpAl, Nat.le_of_lt hCalNW⟩ hCalNW hSpFAl hSpFNW hOutAl hOutNW
      hADig hBDig hTblA hTblB hMStIn
  obtain ⟨stackW', hGlueSt⟩ := glue_word_fin spCal 808 1048 cW' stkW' (by decide)
  have hMF' : stF.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal 1856 stackW').asSep ⋆
      (CryptoRegionV2.byte pOut 32 outB).asSep ⋆ Eq mRest := by
    have h1 := sep_rw (sep_fin_st_out _ _ _ _ _) hMemF
    rw [hGlueSt] at h1
    exact sep_uncarve_rest (sep_rw (sep_fin_st_un _ _ _ _) h1) hSOne
  exact ⟨kBC + kSt, stF, stackW', outB, aNaf, bNaf, i0,
    hBBC.trans hBSt, hLSt.trans hAtEnd.2.1, hPcF, hSpF, hCalF, hMF',
    hi0, hADig, hASum, hBDig, hBSum, hZero, hEnc⟩

public section

/-! ## 4. Grand Finale Headline Theorems (`<= std3`, ZERO Cryptographic Assumptions!) -/

/-- **HEADLINE 1 — Complete Zero-Unproved-Callee Machine-Code Proof of `VerifyingKey::verify_raw`
(`0x6001_2cfe..0x6001_3802`, ALL 837 RV32IMAC Insns, `stackWords = 1856`, `<= std3`):**
Composes `sha512CompressBlocksContract_concrete`, `vr_seg_a1_init`, `vr_seg_a2_update`,
`vr_seg_a3_finalize`, `vr_seg_a4_digest`, `bao1xBoot0_verify_raw_scalar_naf_correct`,
`bao1xBoot0_verify_raw_straus_compress_correct`, and `bao1xBoot0_verify_raw_prep_digest_eq`
directly on `bao1x-boot0.img` with **ZERO unproved callees**, proving:
1. Exact ordered `COMBOHASH` SHA-512 write stream `vrSha512StreamWrites` + ascending `+0..+60`
   digest readout `pfxRd` + `COMBOHASH_SFR_FR`-only poll reads in `pfxWr`,
2. Preservation of `sp`, all 12 `rvCalleeSaved` registers, `Bao1xMmioMemLayout`, and all read-only
   caller buffers (`VerifyingKeyRegion`, `sigPtr`, `frame`), even when `msgPtr` overlaps read-only
   `vkPtr`, `sigPtr`, or `.rodata`, and
3. Trace-scoped `CombohashReadsMatch (pfxRd ++ pfxWr) hMsg → VerifyRawRCalcSpec`! -/
theorem bao1xBoot0_verify_raw_correct (env : MmioEnv 32)
    (hLive : CombohashDriver.CombohashDoneLiveness env)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut vkPtr sigPtr msgPtr ra : BitVec 32) (prehashed : Bool)
    (stackW outInit axW ayW azW atW : Nat → BitVec 32) (pkB sigB : Nat → UInt8)
    (msg : List UInt8) (A : ExtPoint)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hMsgMem : MemReadsBytes st.mach.data.dmem msgPtr msg)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW)
    (hSp : st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * 1856))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = vkPtr)
    (hA2 : st.mach.data.regs.get .a2 = sigPtr)
    (hA3 : st.mach.data.regs.get .a3 = if prehashed then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = msgPtr)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 msg.length)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSr : InSramSpan spBase (4 * 1856))
    (hOutAl : pOut.toNat % 4 = 0) (hOutSr : InSramSpan pOut 32)
    (hVkNW : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hSigSr : InSramSpan sigPtr 64)
    (hMsgLt : msg.length < 2 ^ 32) (hMsgNW : msgPtr.toNat + msg.length < 2 ^ 32)
    (hMsgDisjSt : msg.length = 0 ∨ spBase.toNat + 4 * 1856 ≤ msgPtr.toNat ∨
      msgPtr.toNat + msg.length ≤ spBase.toNat)
    (hRemAl : 128 ≤ msg.length - (if prehashed then 30 else 64) →
      (msgPtr + BitVec.ofNat 32 (if prehashed then 30 else 64)).toNat % 4 = 0)
    (hBAX : Fe2625Bnd (2 ^ 26) axW) (hBAY : Fe2625Bnd (2 ^ 26) ayW)
    (hBAZ : Fe2625Bnd (2 ^ 26) azW) (hBAT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hSLt : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < edL)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 1856 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 8 outInit).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    let domPrefix : List UInt8 := if prehashed then ed25519phDom2 1 [] else []
    let hMsg : List UInt8 := domPrefix ++ rL ++ pkL ++ msg
    ∃ (k : Nat) (st' : MmioState 32) (pfxRd pfxWr : List (MmioEvent 32))
      (rWords stackW' : Nat → BitVec 32) (rCalcB : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = (pfxRd ++ pfxWr) ++ st.mmioLog ∧
      pfxRd = ((List.range 16).map fun j =>
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
          (rWords j) 32).reverse ∧
      (∀ a v w, MmioEvent.read a v w ∈ pfxWr → a = CombohashDriver.COMBOHASH_SFR_FR) ∧
      countOpt2Ifstart pfxWr = 1 ∧
      HasOrderedMmio (pfxRd ++ pfxWr)
        (vrSha512StreamWrites prehashed rL pkL msg ++
         (List.range 16).map fun j =>
           MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j))
             (rWords j) 32) ∧
      st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * 1856) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 1856 stackW').asSep ⋆
        (CryptoRegionV2.byte pOut 32 rCalcB).asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) ∧
      (CombohashReadsMatch (pfxRd ++ pfxWr) hMsg →
        VerifyRawRCalcSpec prehashed pkL rL sL msg A ((List.range 32).map rCalcB)) := by
  intro pkL rL sL domPrefix hMsg
  -- Extract immutable complement `mRest` outside `spBase ∪ pOut`
  have hExRest : ∃ mRest : Mem 32,
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame) mRest ∧
      ((CryptoRegionV2.word spBase 1856 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest) st.mach.data.dmem := by
    have h1 : (((CryptoRegionV2.word spBase 1856 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 8 outInit).asSep) ⋆
        (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
          (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame)) st.mach.data.dmem :=
      sep_ac (by ac_rfl) hMem
    rw [LeanQbe.T.sep_iff] at h1
    rcases h1 with ⟨mW, mR, hu, hi, hW, hR⟩
    have h2 : (((CryptoRegionV2.word spBase 1856 stackW).asSep ⋆
        (CryptoRegionV2.word pOut 8 outInit).asSep) ⋆ Eq mR) st.mach.data.dmem := by
      rw [LeanQbe.T.sep_iff]; exact ⟨mW, mR, hu, hi, hW, rfl⟩
    exact ⟨mR, hR, h2⟩
  obtain ⟨mRest, hRest, hMemRest⟩ := hExRest
  have hM0Split : st.mach.data.dmem =⋆
      ((CryptoRegionV2.word spBase 808 stackW).asSep ⋆
       (CryptoRegionV2.word (spBase + BitVec.ofNat 32 (4 * 808)) 1048
         (fun i => stackW (808 + i))).asSep) ⋆
      (CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest := by
    have hSp := wordRegionV2_split_at spBase 808 1048 stackW (by decide)
    rw [show 808 + 1048 = 1856 from rfl] at hSp
    rw [hSp] at hMemRest; exact hMemRest
  -- Phases 1–3: Segment A (`0x6001_2cfe..0x6001_311a`)
  obtain ⟨kA, sA, calWA, lo0W, s1136G, s2416G, hW, aNaf0, bNaf0, pfxRd, pfxWr,
    hBA, hLA, hRdEq, hWrRds, hWrOpt2, hOrdA, hPA, hSpA, hS1A, hS2A, hS7A, hLayA, hMA⟩ :=
    vr_seg_a_readonly_msg env st mRest spBase pOut vkPtr sigPtr msgPtr ra prehashed
      stackW (fun i => stackW (808 + i)) outInit axW ayW azW atW pkB sigB msg frame
      hLay hMsgMem hLive hPc hSp hA0 hA1 hA2 hA3 hA4 hA5 hRa hSpAl hSpSr hOutSr hVkNW hVkDom
      hSigSr hMsgLt hMsgNW hMsgDisjSt hRemAl hRest hM0Split
  -- Show `mRest` agrees with `sA.dmem` on all of ROM (since `spBase` and `pOut` are in SRAM)
  have hRestRom : ∀ off len, off + len ≤ bao1xBoot0Size →
      ∀ i < len, mRest.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
        sA.mach.data.dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) := by
    intro off len hFit i hi
    have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
    have hS : SRAM_BASE.toNat = 0x6100_0000 := by decide
    have hSz : bao1xBoot0Size = 93296 := rfl
    have hSpNW := inSramSpan_noWrap hSpSr
    have hOutNW := inSramSpan_noWrap hOutSr
    have hOffTo : (BOOT0_START + BitVec.ofNat 32 off).toNat = 0x6000_0000 + off :=
      bv32_add_ofNat_toNat_vr (by omega)
    have h0' : ((CryptoRegionV2.word spBase 1856 stackW).asSep ⋆
        ((CryptoRegionV2.word pOut 8 outInit).asSep ⋆ Eq mRest)) st.mach.data.dmem :=
      sep_ac (by ac_rfl) hMemRest
    rw [LeanQbe.T.sep_iff] at h0'
    rcases h0' with ⟨mW0, mR0, hu0, hi0, hW0, hR0⟩
    have hg0 : st.mach.data.dmem.get?
        (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
        mRest.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) := by
      have g1 := sep_word_get?_out (base := spBase) (n := 1856) (by decide)
        (by rw [LeanQbe.T.sep_iff]; exact ⟨mW0, mR0, hu0, hi0, hW0, rfl⟩)
        (disjoint_sub_ge_fin (a1 := spBase) (n1 := 4 * 1856)
          (a2 := BOOT0_START + BitVec.ofNat 32 off) (n2 := len)
          (by omega) (by omega) (Or.inr (by have := hSpSr.1; omega)) hi)
      have g2 := sep_word_get?_out (base := pOut) (n := 8) (by decide) hR0
        (disjoint_sub_ge_fin (a1 := pOut) (n1 := 32)
          (a2 := BOOT0_START + BitVec.ofNat 32 off) (n2 := len)
          (by omega) (by omega) (Or.inr (by have := hOutSr.1; omega)) hi)
      exact g1.trans g2
    have hL0 := loadInt1_get?_fin (hLay.2.1 (off + i) (by omega))
    have hLA1 := loadInt1_get?_fin (hLayA.2.1 (off + i) (by omega))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hg0 ⊢
    rw [← hg0, hL0, hLA1]
  -- Phases 4–5: Segments B + C + Straus + Compress + Epilogue (`0x6001_311a..0x6001_3802`)
  have hSBnd : leBytesToNat sL < 2 ^ 255 := Nat.lt_trans hSLt (by decide +kernel)
  obtain ⟨kBCSt, stF, stackW', rCalcB, aNaf, bNaf, i0, hBBCSt, hLBCSt, hPcF, hSpF, hCalF, hMFRest,
    hi0, hADig, hASum, hBDig, hBSum, hZero, hEnc⟩ :=
    vr_seg_bc_straus_rodata env sA mRest spBase pOut calWA lo0W axW ayW azW atW s1136G s2416G hW
      (fun i => stackW (808 + i))
      (fun i => match i with
        | 0 => st.mach.data.regs.get .s11 | 1 => st.mach.data.regs.get .s10
        | 2 => st.mach.data.regs.get .s9 | 3 => st.mach.data.regs.get .s8
        | 4 => st.mach.data.regs.get .s7 | 5 => st.mach.data.regs.get .s6
        | 6 => st.mach.data.regs.get .s5 | 7 => st.mach.data.regs.get .s4
        | 8 => st.mach.data.regs.get .s3 | 9 => st.mach.data.regs.get .s2
        | 10 => st.mach.data.regs.get .s1 | 11 => st.mach.data.regs.get .s0
        | 12 => ra | _ => stackW (808 + (1035 + i)))
      outInit sigB aNaf0 bNaf0 A hLayA hPA hSpA hS1A hS2A hS7A hRaAl hSpAl hSpSr hOutAl hOutSr
      hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT hSBnd hRestRom hMA
  have hLayF : Bao1xMmioMemLayout stF.mach.data.dmem :=
    layout_of_sram_replace2 hLay hSpSr hOutSr hMemRest hMFRest
  have hChalEq : vrSha512Challenge prehashed rL pkL msg = hMsg := by
    cases prehashed <;> simp [hMsg, domPrefix, vrSha512Challenge, vrSha512Prefix, ed25519phDom2]
  have hMFFinal : stF.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 1856 stackW').asSep ⋆
      (CryptoRegionV2.byte pOut 32 rCalcB).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
      (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆ frame :=
    sep_ac (by ac_rfl) (sep_reattach_rest
      (W := (CryptoRegionV2.word spBase 1856 stackW').asSep ⋆
        (CryptoRegionV2.byte pOut 32 rCalcB).asSep) hMFRest hRest)
  refine ⟨kA + kBCSt, stF, pfxRd, pfxWr, hW, stackW', rCalcB, hBA.trans hBBCSt,
    hLBCSt.trans hLA, hRdEq, hWrRds, hWrOpt2, hOrdA, hPcF, hSpF, cal12_to_rvCalleeSaved hCalF,
    hLayF, hMFFinal, fun hMatch => ?_⟩
  have hHwRead : ∀ j < 16, ∀ val : BitVec 32,
      HasMmioEvent (pfxRd ++ pfxWr) (.read (0x4002_0600#32 + BitVec.ofNat 32 (4 * j)) val 32) →
      val = vrBytesU32LEAt (sha512 (vrSha512Challenge prehashed rL pkL msg)) (4 * j) := by
    intro j hj val hv; rw [hChalEq]; exact hMatch j hj val hv
  have hDig := (bao1xBoot0_verify_raw_prep_digest_eq hOrdA hASum hHwRead).2
  rw [hChalEq] at hDig
  exact ⟨aNaf, bNaf, i0, hi0, hADig, hDig, hBDig, hBSum, hZero, hEnc⟩

/-- **HEADLINE 2 — Zero-Assumption Concrete Instantiation of `VerifyRawContract env`
(`verifyRawContract_concrete`, `stackWords = 1856 ≤ 3992`, `<= std3`):**
Discharges the sole remaining contract parameter of `Boot0Ed25519OuterWrappers` and
`Boot0Ed25519Rfc8032Bridge` directly from `bao1xBoot0_verify_raw_correct`! -/
noncomputable def verifyRawContract_concrete (env : MmioEnv 32)
    (hLive : CombohashDriver.CombohashDoneLiveness env) : VerifyRawContract env where
  stackWords := 1856
  hStackPos := by decide
  run := fun st frame spBase pOut vkPtr sigPtr msgPtr ra prehashed stackW outInit
      axW ayW azW atW pkB sigB msg A hLay hMsg hPc hSp hA0 hA1 hA2 hA3 hA4 hA5 hRa hRaAl
      hSpAl hSpSr hOutAl hOutSr _ hVkNW hVkDom _ hSigSr hMsgLt hMsgNW hMsgDisjSt hRemAl
      hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT hSLt hMem => by
    obtain ⟨k, st', pfxRd, pfxWr, rWords, stackW', rCalcB, hB, hL, hRd, hWr, hOpt2, _, hPc', hSp',
      hCal, hLay', hMem', hSpec⟩ :=
      bao1xBoot0_verify_raw_correct env hLive st frame spBase pOut vkPtr sigPtr msgPtr ra
        prehashed stackW outInit axW ayW azW atW pkB sigB msg A hLay hMsg hPc hSp hA0 hA1 hA2 hA3
        hA4 hA5 hRa hRaAl hSpAl hSpSr hOutAl hOutSr hVkNW hVkDom hSigSr hMsgLt hMsgNW hMsgDisjSt
        hRemAl hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT hSLt hMem
    exact ⟨k, st', pfxRd, pfxWr, rWords, stackW', rCalcB, hB, hL, hRd, hWr, hOpt2, hPc', hSp',
      hCal, hLay', hMem', hSpec⟩

theorem verifyRawContract_concrete_stackWords (env : MmioEnv 32)
    (hLive : CombohashDriver.CombohashDoneLiveness env) :
    (verifyRawContract_concrete env hLive).stackWords = 1856 := by rfl

/-- **Zero-Hypothesis Concrete Non-Vacuity of FULL `OuterWrapperContracts env` & Multi-Call
Event-Count Separation (Closing Audit R94 `P2-1` & R96 `P0-1`/`P2-2`, `<= std3`):**
Exhibits a concrete `env : MmioEnv 32` inhabiting `CombohashDoneLiveness env`,
`Nonempty (VerifyRawContract env)`, and `Nonempty (OuterWrapperContracts env)`, together with
universal `multiCall_countOpt2_separation` proving that appending `validate_image`'s mandatory
`OPT2 := 4` reset (`0x6000_af70` / `0x6000_b1d4`) strictly excludes Visit #2 from the single-call
`(1, 32)` / `(1, 16)` count predicates across all 4 multi-call scenarios! -/
theorem outerWrapperContracts_concrete_nonvacuous :
    ∃ env : MmioEnv 32,
      CombohashDriver.CombohashDoneLiveness env ∧
      Nonempty (VerifyRawContract env) ∧
      Nonempty (OuterWrapperContracts env) ∧
      (∀ pfxAfter pfx1 : List (MmioEvent 32),
        let pfx2 := pfxAfter ++ [MmioEvent.write CombohashDriver.COMBOHASH_SFR_OPT2 4#32 32] ++ pfx1
        ((1 ≤ countOpt2Ifstart pfx1 ∨ 1 ≤ countOpt2Ifstart pfxAfter) →
          2 ≤ countOpt2Ifstart pfx2 ∧
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16))) ∧
        ((countDigestReads pfx1 = 0 ∧
          (countDigestReads pfxAfter = 0 ∨ countDigestReads pfxAfter = 8)) →
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 32)) ∧
          ¬(pfx2 = [] ∨ (countOpt2Ifstart pfx2 = 1 ∧ countDigestReads pfx2 = 16)))) := by
  let env : MmioEnv 32 :=
    { mmioRead := fun _ addr w =>
        if addr == CombohashDriver.COMBOHASH_SFR_FR then BitVec.ofNat w 1 else BitVec.ofNat w 0
      extMip := fun _ => 0#32 }
  have hLive : CombohashDriver.CombohashDoneLiveness env := fun _ =>
    ⟨0, by simp [env, CombohashDriver.COMBOHASH_SFR_FR]⟩
  exact ⟨env, hLive, ⟨verifyRawContract_concrete env hLive⟩,
    ⟨{ hLive := hLive, verifyRaw := verifyRawContract_concrete env hLive }⟩,
    fun pfxAfter pfx1 =>
      let h := multiCall_countOpt2_separation pfxAfter pfx1
      ⟨h.2.2.2.1, h.2.2.2.2⟩⟩

/-- **HEADLINE 3 — Zero-Cryptographic-Assumption `SigCheckRunContract` for Official `v0.10.0`
`bao1x-boot0.img` (`bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump`, `<= std3`):**
Instantiates `SigCheckRunContract env rfc8032Ed25519phOracle hRun` with **ZERO cryptographic
assumptions** and **ZERO unproved callees**, given ONLY:
- `hLive : CombohashDriver.CombohashDoneLiveness env` (external M0 hardware poll readiness),
- `hCallerFrame : InSramSpan spVal 1352` (`validate_image`'s SRAM frame above `spVal`),
- `hMsgNoWrap` (`aadLen ≠ 0 → a1 + a2 < 2^32`), and
- `hFromFirstRet` (`hRun.disc ≠ 0#32 → ...`), `hPhFirstRet` (`pfx = [] ∨ (1, 32)`), and
  `hStFirstRet` (`pfx = [] ∨ (1, 16)`) — event-count/`sp`-scoped `FirstReturnSteps` premises
  that strictly separate Visit #1 from Visit #2 across paranoid recheck, `self_check 1 → 2`,
  `boot_order` fallback, and the intra-`validate_image` 4-key loop
  (`multiCall_countOpt2_separation`; a future Stage-2 `Boot0StepsInCrypto` upgrade can eliminate
  these 3 premises altogether). -/
theorem bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump {env : MmioEnv 32}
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
    SigCheckRunContract env rfc8032Ed25519phOracle hRun :=
  bao1xBoot0_sigCheckRunContract_rfc8032_of_verifyRaw
    (verifyRawContract_concrete env hLive)
    (by rw [verifyRawContract_concrete_stackWords]; decide)
    hLive hRun hCallerFrame hMsgNoWrap hFromFirstRet hPhFirstRet hStFirstRet

/-- **HEADLINE 4 (CROWN JEWEL) — End-to-End Zero-Cryptographic-Assumption `rust_entry` RFC 8032
Ed25519ph / Strict Ed25519 Boot Security Theorem (`bao1xBoot0_rustEntry_rfc8032_endToEnd`,
`<= std3`):**
Directly over official `v0.10.0` `bao1x-boot0.img` under unified M-mode `Boot0Steps` with **ZERO
cryptographic oracle assumptions**: for ANY `RustEntryBootRun env cfg hdr spMain spVal dmem0 st0
stEnd` (given ONLY external `CombohashDoneLiveness env`, caller SRAM frame `InSramSpan spVal 1352`,
strict-arm `hMsgNoWrap`, and the 3 multi-call-safe event-count/`sp`-scoped `FirstReturnSteps`
premises), proves:
1. A single continuous `Boot0Steps` trace from `st0` to `stEnd`,
2. `JumpedToBoot1 stEnd cfg.imgBase` (`pc32 = cfg.imgBase`, `a0 = KERNEL_START`, `a1 = 0`),
3. Genuine RFC 8032 Ed25519ph / strict Ed25519 `ImageAcceptedUnderKey rfc8032Ed25519phOracle dmem0
   cfg.imgBase hdr k` under one of the 4 non-revoked burned-in root keys `k : Fin 4`, AND
4. If the developer key (`DEVELOPER_KEY_SLOT = 3`, tag `"dev "`) signed the image, full
   `SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec stEnd.mmioLog` holds before handoff! -/
theorem bao1xBoot0_rustEntry_rfc8032_endToEnd {env : MmioEnv 32}
    (hLive : CombohashDriver.CombohashDoneLiveness env)
    {cfg : Boot0SecConfig} {hdr : SigBlockHeader} {spMain spVal : BitVec 32}
    {dmem0 : Mem 32} {st0 stEnd : MmioState 32}
    (hRun : RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stEnd)
    (hCallerFrame : InSramSpan spVal 1352)
    (hMsgNoWrap : hdr.aadLen ≠ 0#32 →
      (hRun.valRun.stSigCall.mach.data.regs.get .a1).toNat +
      (hRun.valRun.stSigCall.mach.data.regs.get .a2).toNat < 2 ^ 32)
    (hFromFirstRet : hRun.valRun.disc ≠ 0#32 → ∀ n st',
      Boot0Steps env n hRun.valRun.stFromCall st' →
      st'.mach.pc = pc64 0x6000_ad70#32 →
      st'.mmioLog = hRun.valRun.stFromCall.mmioLog →
      st'.mach.data.regs.get .sp = spVal →
      FirstReturnSteps env n 0x6000_ad70#32 hRun.valRun.stFromCall st')
    (hPhFirstRet : hdr.aadLen = 0#32 → ∀ k st',
      Boot0Steps env k hRun.valRun.stSigCall st' →
      st'.mach.pc = pc64 0x6000_b66a#32 →
      st'.mach.data.regs.get .sp = spVal →
      (∃ pfx, st'.mmioLog = pfx ++ hRun.valRun.stSigCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32))) →
      FirstReturnSteps env k 0x6000_b66a#32 hRun.valRun.stSigCall st')
    (hStFirstRet : hdr.aadLen ≠ 0#32 → ∀ k st',
      Boot0Steps env k hRun.valRun.stSigCall st' →
      st'.mach.pc = pc64 0x6000_b5c4#32 →
      st'.mach.data.regs.get .sp = spVal →
      (∃ pfx, st'.mmioLog = pfx ++ hRun.valRun.stSigCall.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) →
      FirstReturnSteps env k 0x6000_b5c4#32 hRun.valRun.stSigCall st') :
    (∃ N : Nat, Boot0Steps env N st0 stEnd) ∧
    JumpedToBoot1 stEnd cfg.imgBase ∧
    ∃ k : Fin 4,
      ImageAcceptedUnderKey rfc8032Ed25519phOracle dmem0 cfg.imgBase hdr k ∧
      (k.val = DEVELOPER_KEY_SLOT →
        SecretsWipedStrongSpec stEnd.mmioLog ∧ SecretsWipedSpec stEnd.mmioLog) :=
  (bao1xBoot0_rustEntry_boot_policy env rfc8032Ed25519phOracle).1 cfg hdr spMain spVal dmem0 st0
    stEnd hRun
    (bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump hLive hRun.valRun hCallerFrame hMsgNoWrap
      hFromFirstRet hPhFirstRet hStFirstRet)

end

/-! ## 5. Axiom Purity Guards (`<= std3`: Strictly `propext`, `Classical.choice`, `Quot.sound`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sha512CompressBlocksContract_concrete'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sha512CompressBlocksContract_concrete

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.verifyRawContract_concrete'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifyRawContract_concrete

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.outerWrapperContracts_concrete_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outerWrapperContracts_concrete_nonvacuous

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_sigCheckRunContract_rfc8032_zeroAssump

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_rustEntry_rfc8032_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_rustEntry_rfc8032_endToEnd

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
