/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.All

/-!
# Clean `Imem` ↔ Kraken Stack-Memory Bridge (`Ecdh4Bio.StackMem`)

Bridges pure `Imem` stack word-slices (`imemReadWords`, `imemReadFe8`, `imemAgreeOutside`) with
Kraken separation-logic predicates (`wordsAt`, `WordsReadable`, `fe8At`, `Fe8Readable`) and
`BioImemKrakenRel`, so lifted `P256.Subr.All` subroutines expose purely `Imem`-level contracts
without leaking any Kraken `Mem 32` / `MachineState 32` internals to `Core0..3Exec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open Std.ExtHashMap
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Pure `Imem` Word-Slice & `Fe8` Readers -/

/-- Read `n` consecutive 32-bit words from `im` starting at byte address `addr`. -/
def imemReadWords (im : Imem) (addr : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => im.readWord (BitVec.ofNat 10 (addr.toNat / 4)) :: imemReadWords im (addr + 4#32) n

/-- Read an 8-limb `Fe8` from `im` starting at byte address `addr`. -/
noncomputable def imemReadFe8 (im : Imem) (addr : BitVec 32) : Fe8 :=
  { l0 := im.readWord (BitVec.ofNat 10 (addr.toNat / 4))
    l1 := im.readWord (BitVec.ofNat 10 ((addr + 4#32).toNat / 4))
    l2 := im.readWord (BitVec.ofNat 10 ((addr + 8#32).toNat / 4))
    l3 := im.readWord (BitVec.ofNat 10 ((addr + 12#32).toNat / 4))
    l4 := im.readWord (BitVec.ofNat 10 ((addr + 16#32).toNat / 4))
    l5 := im.readWord (BitVec.ofNat 10 ((addr + 20#32).toNat / 4))
    l6 := im.readWord (BitVec.ofNat 10 ((addr + 24#32).toNat / 4))
    l7 := im.readWord (BitVec.ofNat 10 ((addr + 28#32).toNat / 4)) }

theorem imemReadWords_length (im : Imem) (addr : BitVec 32) (n : Nat) :
    (imemReadWords im addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp [imemReadWords, ih]

theorem imemReadFe8_toList (im : Imem) (addr : BitVec 32) :
    (imemReadFe8 im addr).toList = imemReadWords im addr 8 := by
  have h1 : addr + 4#32 + 4#32 = addr + 8#32 := by bv_omega
  have h2 : addr + 8#32 + 4#32 = addr + 12#32 := by bv_omega
  have h3 : addr + 12#32 + 4#32 = addr + 16#32 := by bv_omega
  have h4 : addr + 16#32 + 4#32 = addr + 20#32 := by bv_omega
  have h5 : addr + 20#32 + 4#32 = addr + 24#32 := by bv_omega
  have h6 : addr + 24#32 + 4#32 = addr + 28#32 := by bv_omega
  simp only [imemReadFe8, Fe8.toList, imemReadWords, h1, h2, h3, h4, h5, h6]

theorem imemReadWords_getElem (im : Imem) (addr : BitVec 32) (n : Nat)
    (hfit : addr.toNat + 4 * n ≤ 0x1000) (i : Nat) (hi : i < n) :
    (imemReadWords im addr n)[i]'(by rw [imemReadWords_length]; exact hi) =
      im.readWord (BitVec.ofNat 10 (addr.toNat / 4 + i)) := by
  induction n generalizing addr i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [imemReadWords]
    | succ j =>
      have hadd : (addr + 4#32).toNat = addr.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [imemReadWords, List.getElem_cons_succ]
      rw [ih (addr + 4#32) (by omega) j (by omega), hadd]
      congr 2
      omega

theorem imemReadWords_agreeOutside {im im' : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im im' lo hi) {addr : BitVec 32} {n : Nat}
    (hal : addr.toNat % 4 = 0) (hfit : addr.toNat + 4 * n ≤ 0x1000)
    (hdisj : addr.toNat / 4 + n ≤ lo ∨ hi ≤ addr.toNat / 4) :
    imemReadWords im' addr n = imemReadWords im addr n := by
  apply List.ext_getElem
  · simp [imemReadWords_length]
  · intro i h1 h2
    have hi' : i < n := by rw [imemReadWords_length] at h1; exact h1
    rw [imemReadWords_getElem im' addr n hfit i hi', imemReadWords_getElem im addr n hfit i hi']
    exact hag (addr.toNat / 4 + i) (by omega) (by omega)

theorem imemReadFe8_agreeOutside {im im' : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im im' lo hi) {addr : BitVec 32}
    (hal : addr.toNat % 4 = 0) (hfit : addr.toNat + 32 ≤ 0x1000)
    (hdisj : addr.toNat / 4 + 8 ≤ lo ∨ hi ≤ addr.toNat / 4) :
    imemReadFe8 im' addr = imemReadFe8 im addr := by
  have h := imemReadWords_agreeOutside hag hal hfit hdisj
  rw [← imemReadFe8_toList im' addr, ← imemReadFe8_toList im addr] at h
  cases hx : imemReadFe8 im' addr
  cases hy : imemReadFe8 im addr
  rw [hx, hy] at h
  simp only [Fe8.toList, List.cons.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
  rfl

/-! ## 2. Kraken Stack-Region `Mem 32` via `List.At` & `Mem.At_append_sep` -/

/-- Flat little-endian byte list of `n` consecutive words of `im` starting at word index `lo`. -/
noncomputable def imemRangeBytes (im : Imem) (lo : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 lo))).toBytes ++
      imemRangeBytes im (lo + 1) n

/-- Contiguous `n`-word Kraken `Mem 32` built via `List.At`. -/
noncomputable def imemRangeMem (im : Imem) (lo n : Nat) : Mem 32 :=
  (imemRangeBytes im lo n).At (BitVec.ofNat 32 (4 * lo))

/-- Core `cid`'s complete stack Kraken `Mem 32` covering `[coreStackBase cid, 0x1000)`. -/
noncomputable def imemStackDmem (cid : CoreId) (im : Imem) : Mem 32 :=
  imemRangeMem im (coreStackWord cid) (1024 - coreStackWord cid)

/-- Exact complementary stack frame around `[addr, addr + 4*n)` inside core `cid`'s stack. -/
noncomputable def stackFrame (cid : CoreId) (im : Imem) (addr : BitVec 32) (n : Nat) :
    Mem 32 → Prop :=
  Eq (imemRangeMem im (coreStackWord cid) (addr.toNat / 4 - coreStackWord cid)) ⋆
  Eq (imemRangeMem im (addr.toNat / 4 + n) (1024 - (addr.toNat / 4 + n)))

private theorem uint32_toBytes_length (v : UInt32) : v.toBytes.length = 4 := rfl

private theorem uint32_toBytes_getElem (v : UInt32) (i : Nat) (hi : i < 4) :
    (v.toBytes[i]'hi).toBitVec = v.toBitVec.extractLsb' (8 * i) 8 := by
  cases v with
  | ofBitVec bv =>
    have hlt := bv.isLt
    have hti : bv.toInt = if bv.toNat < 2 ^ 31 then (bv.toNat : Int) else (bv.toNat : Int) -
      2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond]
      by_cases h : 2 * bv.toNat < 2 ^ 32
      · simp [h, show bv.toNat < 2 ^ 31 by omega]
      · simp [h, show ¬bv.toNat < 2 ^ 31 by omega]
    have h0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h0123 with rfl | rfl | rfl | rfl <;>
      (apply BitVec.eq_of_toNat_eq
       simp only [UInt32.toBytes, Int.toBytes, Int.take,
         List.getElem_cons_zero, List.getElem_cons_succ, Nat.toUInt8,
         BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hti]
       change (UInt8.ofNat _).toBitVec.toNat = _
       simp only [UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.toNat_ofNat]
       by_cases hs : bv.toNat < 2 ^ 31 <;> simp only [hs, ↓reduceIte] <;>
         (have hpow : (2 : Int) ^ 8 = 256 := rfl
          rw [hpow]
          omega))

theorem imemRangeBytes_length (im : Imem) (lo n : Nat) :
    (imemRangeBytes im lo n).length = 4 * n := by
  induction n generalizing lo with
  | zero => rfl
  | succ k ih =>
    simp only [imemRangeBytes, List.length_append, uint32_toBytes_length, ih]
    omega

theorem imemRangeBytes_append (im : Imem) (lo n₁ n₂ : Nat) :
    imemRangeBytes im lo (n₁ + n₂) =
      imemRangeBytes im lo n₁ ++ imemRangeBytes im (lo + n₁) n₂ := by
  induction n₁ generalizing lo with
  | zero => simp [imemRangeBytes]
  | succ k ih =>
    rw [show k + 1 + n₂ = (k + n₂) + 1 by omega]
    simp only [imemRangeBytes, ih (lo + 1), List.append_assoc,
      show lo + 1 + k = lo + (k + 1) by omega]

theorem imemRangeBytes_getElem (im : Imem) (lo n : Nat) (i : Nat) (hi : i < 4 * n) :
    ((imemRangeBytes im lo n)[i]'(by rw [imemRangeBytes_length]; exact hi)).toBitVec =
      (im.readWord (BitVec.ofNat 10 (lo + i / 4))).extractLsb' (8 * (i % 4)) 8 := by
  induction n generalizing lo i with
  | zero => omega
  | succ k ih =>
    by_cases h4 : i < 4
    · simp only [imemRangeBytes]
      rw [List.getElem_append_left (by rw [uint32_toBytes_length]; exact h4)]
      simp only [show i / 4 = 0 by omega, show i % 4 = i by omega, Nat.add_zero]
      exact uint32_toBytes_getElem (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 lo))) i h4
    · have hge4 : (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 lo))).toBytes.length ≤ i := by
        rw [uint32_toBytes_length]; omega
      have hlen : i < ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 lo))).toBytes ++
          imemRangeBytes im (lo + 1) k).length := by
        rw [List.length_append, uint32_toBytes_length, imemRangeBytes_length]; omega
      change (((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 lo))).toBytes ++
        imemRangeBytes im (lo + 1) k)[i]'hlen).toBitVec = _
      rw [List.getElem_append_right hge4]
      have hsub : ((imemRangeBytes im (lo + 1) k)[i -
        (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 lo))).toBytes.length]'(by
          rw [uint32_toBytes_length, imemRangeBytes_length]; omega)).toBitVec =
          ((imemRangeBytes im (lo + 1) k)[i -
            4]'(by rw [imemRangeBytes_length]; omega)).toBitVec := by
        simp only [uint32_toBytes_length]
      rw [hsub, ih (lo + 1) (i - 4) (by omega)]
      rw [show lo + 1 + (i - 4) / 4 = lo + i / 4 by omega, show (i - 4) % 4 = i % 4 by omega]

theorem imemRangeMem_eq_sep (im : Imem) (lo n₁ n₂ : Nat) (hfit : lo + n₁ + n₂ ≤ 1024) :
    Eq (imemRangeMem im lo (n₁ + n₂)) =
      Eq (imemRangeMem im lo n₁) ⋆ Eq (imemRangeMem im (lo + n₁) n₂) := by
  unfold imemRangeMem
  rw [imemRangeBytes_append im lo n₁ n₂,
    Mem.At_append_sep _ _ _ (by rw [imemRangeBytes_length, imemRangeBytes_length]; omega),
    imemRangeBytes_length]
  have haddr : BitVec.ofNat 32 (4 * lo) + BitVec.ofNat 32 (4 * n₁) =
      BitVec.ofNat 32 (4 * (lo + n₁)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr]

theorem imemRangeMem_eq_wordsAt (im : Imem) (lo n : Nat) (hfit : lo + n ≤ 1024) :
    Eq (imemRangeMem im lo n) =
      wordsAt (BitVec.ofNat 32 (4 * lo)) (imemReadWords im (BitVec.ofNat 32 (4 * lo)) n) := by
  induction n generalizing lo with
  | zero =>
    unfold imemRangeMem imemRangeBytes wordsAt imemReadWords
    congr 1
    apply Std.ExtHashMap.ext_getElem?
    intro k
    rw [Std.ExtHashMap.getElem?_empty, _root_.get?_At _ _ _ (by decide)]
    rfl
  | succ k ih =>
    have hdiv : (BitVec.ofNat 32 (4 * lo)).toNat / 4 = lo := by
      simp only [BitVec.toNat_ofNat]; omega
    have hadd4 : BitVec.ofNat 32 (4 * lo) + 4#32 = BitVec.ofNat 32 (4 * (lo + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold imemRangeMem imemRangeBytes imemReadWords wordsAt
    rw [Mem.At_append_sep _ _ _ (by rw [uint32_toBytes_length, imemRangeBytes_length]; omega),
      uint32_toBytes_length, hdiv, show BitVec.ofNat 32 4 = 4#32 from rfl, hadd4]
    change Eq ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 lo))).At (BitVec.ofNat 32 (4 * lo))) ⋆
        Eq (imemRangeMem im (lo + 1) k) = _
    rw [ih (lo + 1) (by omega)]

theorem imemStackDmem_dom (cid : CoreId) (im : Imem) :
    StackDmemDom cid (imemStackDmem cid im) := by
  intro a ha
  unfold imemStackDmem imemRangeMem at ha
  rw [_root_.mem_At_iff, imemRangeBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩
  have hle := coreStackWord_lt_1024 cid
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem imemStackDmem_sep_words (cid : CoreId) (im : Imem) (addr : BitVec 32) (n : Nat)
    (hal : addr.toNat % 4 = 0)
    (hlo : coreStackBase cid ≤ addr.toNat) (hhi : addr.toNat + 4 * n ≤ 0x1000) :
    imemStackDmem cid im =⋆ wordsAt addr (imemReadWords im addr n) ⋆ stackFrame cid im addr n := by
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have haddrEq : BitVec.ofNat 32 (4 * (addr.toNat / 4)) = addr := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have h1 : 1024 - coreStackWord cid =
      (addr.toNat / 4 - coreStackWord cid) + (n + (1024 - (addr.toNat / 4 + n))) := by omega
  have heq : Eq (imemStackDmem cid im) =
      wordsAt addr (imemReadWords im addr n) ⋆ stackFrame cid im addr n := by
    unfold imemStackDmem stackFrame
    rw [h1, imemRangeMem_eq_sep im (coreStackWord cid) (addr.toNat / 4 - coreStackWord cid)
        (n + (1024 - (addr.toNat / 4 + n))) (by omega),
      show coreStackWord cid + (addr.toNat / 4 - coreStackWord cid) = addr.toNat / 4 by omega,
      imemRangeMem_eq_sep im (addr.toNat / 4) n (1024 - (addr.toNat / 4 + n)) (by omega),
      imemRangeMem_eq_wordsAt im (addr.toNat / 4) n (by omega), haddrEq,
      Std.ExtHashMap.sep_comm_l]
  rw [← heq]

theorem imemRangeMem_eq_fe8At (im : Imem) (lo : Nat) (hfit : lo + 8 ≤ 1024) :
    Eq (imemRangeMem im lo 8) =
      fe8At (BitVec.ofNat 32 (4 * lo)) (imemReadFe8 im (BitVec.ofNat 32 (4 * lo))) := by
  have hstep : ∀ k : Nat, k < 8 →
      Eq (imemRangeMem im (lo + k) (8 - k)) =
        Eq ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 (lo + k)))).At
            (BitVec.ofNat 32 (4 * lo) + BitVec.ofNat 32 (4 * k))) ⋆
        Eq (imemRangeMem im (lo + k + 1) (8 - (k + 1))) := fun k hk => by
    have h1 : 8 - k = 1 + (8 - (k + 1)) := by omega
    rw [h1, imemRangeMem_eq_sep im (lo + k) 1 (8 - (k + 1)) (by omega)]
    have h1w : imemRangeMem im (lo + k) 1 =
        (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 (lo + k)))).At
          (BitVec.ofNat 32 (4 * lo) + BitVec.ofNat 32 (4 * k)) := by
      have ha : BitVec.ofNat 32 (4 * (lo + k)) =
          BitVec.ofNat 32 (4 * lo) + BitVec.ofNat 32 (4 * k) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      change ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 (lo + k)))).toBytes ++ []).At
        (BitVec.ofNat 32 (4 * (lo + k))) = _
      rw [List.append_nil, ha]; rfl
    rw [h1w]
  have h7 : imemRangeMem im (lo + 7) 1 =
      (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 (lo + 7)))).At
        (BitVec.ofNat 32 (4 * lo) + 28#32) := by
    have ha : BitVec.ofNat 32 (4 * (lo + 7)) = BitVec.ofNat 32 (4 * lo) + 28#32 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    change ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 (lo + 7)))).toBytes ++ []).At
      (BitVec.ofNat 32 (4 * (lo + 7))) = _
    rw [List.append_nil, ha]; rfl
  have hdiv : ∀ k : Nat, k < 8 →
      ((BitVec.ofNat 32 (4 * lo) + BitVec.ofNat 32 (4 * k)).toNat / 4) = lo + k := fun k hk => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 := hstep 0 (by omega)
  have h1 := hstep 1 (by omega)
  have h2 := hstep 2 (by omega)
  have h3 := hstep 3 (by omega)
  have h4 := hstep 4 (by omega)
  have h5 := hstep 5 (by omega)
  have h6 := hstep 6 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  unfold fe8At imemReadFe8
  have hd0 : (BitVec.ofNat 32 (4 * lo)).toNat / 4 = lo := by simp [BitVec.toNat_ofNat]; omega
  have hd1 : (BitVec.ofNat 32 (4 * lo) + 4#32).toNat / 4 = lo + 1 := hdiv 1 (by omega)
  have hd2 : (BitVec.ofNat 32 (4 * lo) + 8#32).toNat / 4 = lo + 2 := hdiv 2 (by omega)
  have hd3 : (BitVec.ofNat 32 (4 * lo) + 12#32).toNat / 4 = lo + 3 := hdiv 3 (by omega)
  have hd4 : (BitVec.ofNat 32 (4 * lo) + 16#32).toNat / 4 = lo + 4 := hdiv 4 (by omega)
  have hd5 : (BitVec.ofNat 32 (4 * lo) + 20#32).toNat / 4 = lo + 5 := hdiv 5 (by omega)
  have hd6 : (BitVec.ofNat 32 (4 * lo) + 24#32).toNat / 4 = lo + 6 := hdiv 6 (by omega)
  have hd7 : (BitVec.ofNat 32 (4 * lo) + 28#32).toNat / 4 = lo + 7 := hdiv 7 (by omega)
  rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
  simp only [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero,
    show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl, show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl,
    show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl, show BitVec.ofNat 32 (4 * 4) = 16#32 from rfl,
    show BitVec.ofNat 32 (4 * 5) = 20#32 from rfl, show BitVec.ofNat 32 (4 * 6) = 24#32 from rfl,
    Std.ExtHashMap.sep_assoc]

theorem imemStackDmem_sep_fe8 (cid : CoreId) (im : Imem) (addr : BitVec 32)
    (hal : addr.toNat % 4 = 0)
    (hlo : coreStackBase cid ≤ addr.toNat) (hhi : addr.toNat + 32 ≤ 0x1000) :
    imemStackDmem cid im =⋆ fe8At addr (imemReadFe8 im addr) ⋆ stackFrame cid im addr 8 := by
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have haddrEq : BitVec.ofNat 32 (4 * (addr.toNat / 4)) = addr := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have h1 : 1024 - coreStackWord cid =
      (addr.toNat / 4 - coreStackWord cid) + (8 + (1024 - (addr.toNat / 4 + 8))) := by omega
  have heq : Eq (imemStackDmem cid im) =
      fe8At addr (imemReadFe8 im addr) ⋆ stackFrame cid im addr 8 := by
    unfold imemStackDmem stackFrame
    rw [h1, imemRangeMem_eq_sep im (coreStackWord cid) (addr.toNat / 4 - coreStackWord cid)
        (8 + (1024 - (addr.toNat / 4 + 8))) (by omega),
      show coreStackWord cid + (addr.toNat / 4 - coreStackWord cid) = addr.toNat / 4 by omega,
      imemRangeMem_eq_sep im (addr.toNat / 4) 8 (1024 - (addr.toNat / 4 + 8)) (by omega),
      imemRangeMem_eq_fe8At im (addr.toNat / 4) (by omega), haddrEq,
      Std.ExtHashMap.sep_comm_l]
  rw [← heq]

theorem imemStackDmem_wordsReadable (cid : CoreId) (im : Imem) (addr : BitVec 32) (n : Nat)
    (hal : addr.toNat % 4 = 0)
    (hlo : coreStackBase cid ≤ addr.toNat) (hhi : addr.toNat + 4 * n ≤ 0x1000) :
    WordsReadable (imemStackDmem cid im) addr (imemReadWords im addr n) := by
  have h := imemStackDmem_sep_words cid im addr n hal hlo hhi
  have haux : ∀ (dm : Mem 32) (a : BitVec 32) (ws : List (BitVec 32)) (R : Mem 32 → Prop),
      (dm =⋆ wordsAt a ws ⋆ R) → WordsReadable dm a ws := by
    intro dm a ws
    induction ws generalizing a with
    | nil => intro _ _; trivial
    | cons w rest ih =>
      intro R hsep
      unfold wordsAt at hsep
      exact ⟨⟨_, by ecancel⟩, ih (a + 4#32) _ (by ecancel)⟩
  exact haux _ _ _ _ h

theorem imemStackDmem_fe8Readable (cid : CoreId) (im : Imem) (addr : BitVec 32)
    (hal : addr.toNat % 4 = 0)
    (hlo : coreStackBase cid ≤ addr.toNat) (hhi : addr.toNat + 32 ≤ 0x1000) :
    Fe8Readable (imemStackDmem cid im) addr (imemReadFe8 im addr) :=
  fe8Readable_of_sep (imemStackDmem_sep_fe8 cid im addr hal hlo hhi)

/-! ## 3. Extracting Pure `Imem` Postconditions via `Mem.loadBytes_sep` -/

private theorem bioReadByte_local_of_imem (cid : CoreId) (sh : BioSharedState) {a : BitVec 32}
    (ha : a.toNat < 0x1000) :
    bioReadByte cid sh a =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 (a.toNat / 4))).extractLsb' (8 *
        (a.toNat % 4)) 8 := by
  have hmask : (a &&& ~~~3#32).toNat = (a.toNat / 4) * 4 := by
    have h3 : (~~~3#32 : BitVec 32).toNat = 2 ^ 32 - 4 := by decide
    rw [BitVec.toNat_and, h3]; grind
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hmask]
    omega
  have hwIdx : (a &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 (a.toNat / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hmask]
    omega
  have hbIdx : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  unfold bioReadByte bioReadWord32 routeAddr
  simp only [htop, ↓reduceIte, hbIdx, hwIdx]
  have h0123 : a.toNat % 4 = 0 ∨ a.toNat % 4 = 1 ∨ a.toNat % 4 = 2 ∨ a.toNat % 4 = 3 := by omega
  rcases h0123 with h | h | h | h <;> simp [h]

private theorem loadBytes_some_get? {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hl : m.loadBytes a bs.length = some bs) {j : Nat} (hj : j < bs.length) :
    m.get? (a + BitVec.ofNat 32 j) = some (bs[j]'hj) := by
  rw [LeanQbe.T.mem_loadBytes_def] at hl
  have hmap : ∀ (xs : List Nat) (ys : List UInt8),
      (xs.map (fun i => m.get? (a + BitVec.ofNat 32 i))).mapM id = some ys →
      ∃ hlen : ys.length = xs.length,
        ∀ k (hk : k < xs.length),
          m.get? (a + BitVec.ofNat 32 (xs[k]'hk)) = some (ys[k]'(hlen ▸ hk)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hm
      simp only [List.map_nil, List.mapM_nil, pure, Option.some.injEq] at hm
      subst hm
      exact ⟨rfl, fun _ hk => by simp at hk⟩
    | cons x tl ih =>
      intro ys hm
      simp only [List.map_cons, List.mapM_cons, id_eq, bind, Option.bind_eq_some_iff] at hm
      rcases hm with ⟨b, hb, rest, hrest, hcons⟩
      simp only [pure, Option.some.injEq] at hcons
      subst hcons
      rcases ih rest hrest with ⟨hlen, hget⟩
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      cases k with
      | zero => exact hb
      | succ k' => exact hget k' (by simp at hk; omega)
  rcases hmap (List.range bs.length) bs hl with ⟨_, hget⟩
  have h := hget j (by simp [hj])
  simpa [List.getElem_range] using h

private theorem readWord_eq_of_rel_at {cid : CoreId} {c : BioCoreState} {im : Imem}
    {ks : MachineState 32} (hrel : BioImemKrakenRel cid c im ks)
    {a v : BitVec 32} (hal : a.toNat % 4 = 0) (hlt : a.toNat < 0x1000)
    {R : Mem 32 → Prop} (hsep : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) :
    im.readWord (BitVec.ofNat 10 (a.toNat / 4)) = v := by
  let shBase : BioSharedState := {}
  let sh : BioSharedState := { shBase with imems := shBase.imems.set cid im }
  have him : sh.imems.get cid = im := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
  have hr := hrel sh him
  have hload :=
    Mem.loadBytes_sep (UInt32.ofBitVec v).toBytes a 4 R ks.data.dmem hsep rfl (by decide)
  have hbyte : ∀ j : Nat, j < 4 →
      bioReadByte cid sh (a + BitVec.ofNat 32 j) = v.extractLsb' (8 * j) 8 := by
    intro j hj
    have hload' : ks.data.dmem.loadBytes a (UInt32.ofBitVec v).toBytes.length =
        some (UInt32.ofBitVec v).toBytes := hload
    have hget := loadBytes_some_get? hload' (by rw [uint32_toBytes_length]; exact hj)
    have hmem := hr.memEq (a + BitVec.ofNat 32 j) _ hget
    rw [hmem]
    exact uint32_toBytes_getElem (UInt32.ofBitVec v) j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 4 := by omega
  have hltJ : (a + BitVec.ofNat 32 (i / 8)).toNat = a.toNat + i / 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hrb := bioReadByte_local_of_imem cid sh (a := a + BitVec.ofNat 32 (i / 8)) (by omega)
  rw [him, hltJ, show (a.toNat + i / 8) / 4 = a.toNat / 4 by omega,
    show (a.toNat + i / 8) % 4 = i / 8 by omega] at hrb
  have h1 := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hrb.symm.trans (hbyte (i / 8) hj))
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at h1
  exact h1

theorem imem_of_rel_wordsAt {cid : CoreId} {c' : BioCoreState} {im im' : Imem}
    {ks' : MachineState 32} (hrel : BioImemKrakenRel cid c' im' ks')
    (hagStack : imemAgreeOutside im im' (coreStackWord cid) 1024)
    {addr : BitVec 32} {ws' : List (BitVec 32)}
    (hal : addr.toNat % 4 = 0)
    (hlo : coreStackBase cid ≤ addr.toNat) (hhi : addr.toNat + 4 * ws'.length ≤ 0x1000)
    (hsep : ks'.data.dmem =⋆ wordsAt addr ws' ⋆ stackFrame cid im addr ws'.length) :
    imemReadWords im' addr ws'.length = ws' ∧
    imemAgreeOutside im im' (addr.toNat / 4) (addr.toNat / 4 + ws'.length) := by
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  constructor
  · have haux : ∀ (a : BitVec 32) (ws : List (BitVec 32)) (R : Mem 32 → Prop),
        a.toNat % 4 = 0 → a.toNat + 4 * ws.length ≤ 0x1000 →
        (ks'.data.dmem =⋆ wordsAt a ws ⋆ R) → imemReadWords im' a ws.length = ws := by
      intro a ws
      induction ws generalizing a with
      | nil => intro _ _ _ _; rfl
      | cons w rest ih =>
        intro R hal' hhi' hs
        unfold wordsAt at hs
        have hhd := readWord_eq_of_rel_at hrel hal' (by simp at hhi'; omega) (R := _) (by ecancel)
        have h4 : (a + 4#32).toNat = a.toNat + 4 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hhi'; omega
        have htl := ih (a + 4#32) _ (by omega) (by simp at hhi'; omega) (by ecancel)
        simpa [imemReadWords, hhd] using htl
    exact haux addr ws' _ hal hhi hsep
  · intro w hw hdisj
    by_cases hltS : w < coreStackWord cid
    · exact hagStack w hw (.inl hltS)
    · have hreadRange : ∀ (lo n : Nat) (R : Mem 32 → Prop),
          lo + n ≤ 1024 → lo ≤ w → w < lo + n →
          (ks'.data.dmem =⋆ Eq (imemRangeMem im lo n) ⋆ R) →
          im'.readWord (BitVec.ofNat 10 w) = im.readWord (BitVec.ofNat 10 w) := by
        intro lo n R hfit hleW hltW hsr
        have h1 : n = (w - lo) + (1 + (lo + n - (w + 1))) := by omega
        have hEq : Eq (imemRangeMem im lo n) =
            Eq (imemRangeMem im lo (w - lo)) ⋆
            (Eq ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).At (BitVec.ofNat 32 (4 * w))) ⋆
             Eq (imemRangeMem im (w + 1) (lo + n - (w + 1)))) := by
          have hstep := imemRangeMem_eq_sep im lo (w - lo) (1 + (lo + n - (w + 1))) (by omega)
          rw [← h1, show lo + (w - lo) = w by omega,
            imemRangeMem_eq_sep im w 1 (lo + n - (w + 1)) (by omega)] at hstep
          have h1w : imemRangeMem im w 1 =
              (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).At (BitVec.ofNat 32 (4 * w)) := by
            change ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).toBytes ++ []).At
              (BitVec.ofNat 32 (4 * w)) = _
            rw [List.append_nil]
            rfl
          rwa [h1w] at hstep
        rw [hEq, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l,
          Std.ExtHashMap.sep_assoc] at hsr
        have hval := readWord_eq_of_rel_at hrel (a := BitVec.ofNat 32 (4 * w))
          (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega) hsr
        have hdiv : (BitVec.ofNat 32 (4 * w)).toNat / 4 = w := by
          simp only [BitVec.toNat_ofNat]; omega
        rwa [hdiv] at hval
      unfold stackFrame at hsep
      rcases hdisj with hL | hR
      · exact hreadRange (coreStackWord cid) (addr.toNat / 4 - coreStackWord cid) _
          (by omega) (by omega) (by omega) (by ecancel)
      · exact hreadRange (addr.toNat / 4 + ws'.length) (1024 - (addr.toNat / 4 + ws'.length)) _
          (by omega) (by omega) (by omega) (by ecancel)

theorem imem_of_rel_fe8At {cid : CoreId} {c' : BioCoreState} {im im' : Imem}
    {ks' : MachineState 32} (hrel : BioImemKrakenRel cid c' im' ks')
    (hagStack : imemAgreeOutside im im' (coreStackWord cid) 1024)
    {addr : BitVec 32} {x' : Fe8}
    (hal : addr.toNat % 4 = 0)
    (hlo : coreStackBase cid ≤ addr.toNat) (hhi : addr.toNat + 32 ≤ 0x1000)
    (hsep : ks'.data.dmem =⋆ fe8At addr x' ⋆ stackFrame cid im addr 8) :
    imemReadFe8 im' addr = x' ∧
    imemAgreeOutside im im' (addr.toNat / 4) (addr.toNat / 4 + 8) := by
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hsep0 := hsep
  unfold fe8At at hsep0
  have hl0 := readWord_eq_of_rel_at hrel hal (by omega) (R := _) (by ecancel)
  have hl1 := readWord_eq_of_rel_at hrel (a := addr + 4#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl2 := readWord_eq_of_rel_at hrel (a := addr + 8#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl3 := readWord_eq_of_rel_at hrel (a := addr + 12#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl4 := readWord_eq_of_rel_at hrel (a := addr + 16#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl5 := readWord_eq_of_rel_at hrel (a := addr + 20#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl6 := readWord_eq_of_rel_at hrel (a := addr + 24#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl7 := readWord_eq_of_rel_at hrel (a := addr + 28#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  constructor
  · unfold imemReadFe8
    rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
  · intro w hw hdisj
    by_cases hltS : w < coreStackWord cid
    · exact hagStack w hw (.inl hltS)
    · have hreadRange : ∀ (lo n : Nat) (R : Mem 32 → Prop),
          lo + n ≤ 1024 → lo ≤ w → w < lo + n →
          (ks'.data.dmem =⋆ Eq (imemRangeMem im lo n) ⋆ R) →
          im'.readWord (BitVec.ofNat 10 w) = im.readWord (BitVec.ofNat 10 w) := by
        intro lo n R hfit hleW hltW hsr
        have h1 : n = (w - lo) + (1 + (lo + n - (w + 1))) := by omega
        have hEq : Eq (imemRangeMem im lo n) =
            Eq (imemRangeMem im lo (w - lo)) ⋆
            (Eq ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).At (BitVec.ofNat 32 (4 * w))) ⋆
             Eq (imemRangeMem im (w + 1) (lo + n - (w + 1)))) := by
          have hstep := imemRangeMem_eq_sep im lo (w - lo) (1 + (lo + n - (w + 1))) (by omega)
          rw [← h1, show lo + (w - lo) = w by omega,
            imemRangeMem_eq_sep im w 1 (lo + n - (w + 1)) (by omega)] at hstep
          have h1w : imemRangeMem im w 1 =
              (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).At (BitVec.ofNat 32 (4 * w)) := by
            change ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).toBytes ++ []).At
              (BitVec.ofNat 32 (4 * w)) = _
            rw [List.append_nil]
            rfl
          rwa [h1w] at hstep
        rw [hEq, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l,
          Std.ExtHashMap.sep_assoc] at hsr
        have hval := readWord_eq_of_rel_at hrel (a := BitVec.ofNat 32 (4 * w))
          (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega) hsr
        have hdiv : (BitVec.ofNat 32 (4 * w)).toNat / 4 = w := by
          simp only [BitVec.toNat_ofNat]; omega
        rwa [hdiv] at hval
      unfold stackFrame at hsep
      rcases hdisj with hL | hR
      · exact hreadRange (coreStackWord cid) (addr.toNat / 4 - coreStackWord cid) _
          (by omega) (by omega) (by omega) (by ecancel)
      · exact hreadRange (addr.toNat / 4 + 8) (1024 - (addr.toNat / 4 + 8)) _
          (by omega) (by omega) (by omega) (by ecancel)

/-! ## 4. Initial `MachineState 32` Constructor & `BioImemKrakenRel` Builder -/

/-- Build a Kraken `RegFile 32` mirroring `c.regs` (`x1..x15`), `c.gpioMask` (`x26`),
and `c.eventMask` (`x27`). -/
noncomputable def bioToKrakenRegs (c : BioCoreState) : RegFile 32 :=
  { X1 := c.regs.X1, X2 := c.regs.X2, X3 := c.regs.X3, X4 := c.regs.X4,
    X5 := c.regs.X5, X6 := c.regs.X6, X7 := c.regs.X7, X8 := c.regs.X8,
    X9 := c.regs.X9, X10 := c.regs.X10, X11 := c.regs.X11, X12 := c.regs.X12,
    X13 := c.regs.X13, X14 := c.regs.X14, X15 := c.regs.X15,
    X26 := c.gpioMask, X27 := c.eventMask }

theorem bioToKrakenRegs_get (c : BioCoreState) (r : Reg) (hr : r.toNat < 16) :
    (bioToKrakenRegs c).get r = c.regs.get r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

/-- Construct the Kraken `MachineState 32` corresponding to `(cid, c, im)`. -/
noncomputable def mkKrakenState (cid : CoreId) (c : BioCoreState) (im : Imem) : MachineState 32 :=
  { pc := Int64.ofBitVec (c.pc.zeroExtend 64)
    data := { regs := bioToKrakenRegs c, dmem := imemStackDmem cid im } }

private theorem byteAt_bioHalfwordsToBytes_local (hws : List (BitVec 16)) (off : Nat)
    (hoff : off < 2 * hws.length) :
    (byteAt (bioHalfwordsToBytes hws) off).toBitVec =
      if off % 2 = 1 then (hws[off / 2]'(by omega)).extractLsb' 8 8
      else (hws[off / 2]'(by omega)).extractLsb' 0 8 := by
  have hba_lt : ∀ (b : ByteArray) (x : UInt8) (k : Nat) (hk : k < b.size),
      (b.push x)[k]'(by rw [ByteArray.size_push]; omega) = b[k]'hk := fun b x k hk => by
    change (b.data.push x)[k]'(by simp only [Array.size_push]; exact Nat.lt_succ_of_lt hk) =
      b.data[k]'hk
    exact Array.getElem_push_lt hk
  have hba_eq : ∀ (b : ByteArray) (x : UInt8),
      (b.push x)[b.size]'(by rw [ByteArray.size_push]; omega) = x := fun b x => by
    change (b.data.push x)[b.data.size]'(by simp) = x
    exact Array.getElem_push_eq
  have hfoldSz : ∀ (acc : ByteArray) (xs : List (BitVec 16)),
      (xs.foldl (fun a h =>
        (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) acc).size = acc.size + 2 * xs.length := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons h tl ih => simp [List.foldl_cons, ih, ByteArray.size_push]; omega
  have hfoldLt : ∀ (acc : ByteArray) (xs : List (BitVec 16)) (k : Nat) (hk : k < acc.size),
      (xs.foldl (fun a h =>
        (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) acc)[k]'(by rw [hfoldSz]; omega) = acc[k]'hk := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro _ _; rfl
    | cons h tl ih =>
      intro k hk
      simp only [List.foldl_cons]
      have hk2 : k < ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))).size := by simp [ByteArray.size_push]; omega
      rw [ih _ k hk2, hba_lt _ _ k (by simp [ByteArray.size_push]; omega), hba_lt _ _ k hk]
  have hpush : ∀ (acc : ByteArray) (xs : List (BitVec 16)) (i : Nat) (hi : i < 2 * xs.length),
      ((xs.foldl (fun a h =>
        (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) acc)[acc.size +
            i]'(by rw [hfoldSz]; omega)).toBitVec =
        if i % 2 = 1 then (xs[i / 2]'(by omega)).extractLsb' 8 8
        else (xs[i / 2]'(by omega)).extractLsb' 0 8 := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro i hi; simp at hi
    | cons h tl ih =>
      intro i hi
      simp only [List.foldl_cons]
      cases i with
      | zero =>
        have h0eq : acc.size + 0 = acc.size := Nat.add_zero _
        have hlt2 : acc.size < ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
            (UInt8.ofBitVec (h.extractLsb' 8 8))).size := by simp [ByteArray.size_push]; omega
        have hge0 : (tl.foldl (fun a h =>
              (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8)))
              ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8))))[acc.size +
                  0]'(by rw [hfoldSz]; simp [ByteArray.size_push]; omega) =
            (tl.foldl (fun a h =>
              (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8)))
              ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8))))[acc.size]'(by rw [hfoldSz]; omega) := by
          simp only [h0eq]
        rw [hge0, hfoldLt _ tl acc.size hlt2,
          hba_lt _ _ acc.size (by simp [ByteArray.size_push]), hba_eq]
        rfl
      | succ i1 =>
        cases i1 with
        | zero =>
          have h1 : acc.size + 1 = (acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).size := by
            simp [ByteArray.size_push]
          rw [hfoldLt _ tl (acc.size + 1) (by simp [ByteArray.size_push])]
          simp only [h1, hba_eq, UInt8.toBitVec_ofBitVec]
          rfl
        | succ i2 =>
          have h2 : acc.size + (i2 + 2) =
              ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8))).size + i2 := by
            simp [ByteArray.size_push]; omega
          have hih := ih ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
            (UInt8.ofBitVec (h.extractLsb' 8 8))) i2 (by simp at hi; omega)
          have hdiv : (i2 + 1 + 1) / 2 = i2 / 2 + 1 := by omega
          have hmod : (i2 + 1 + 1) % 2 = i2 % 2 := by omega
          have hge : (tl.foldl (fun a h =>
              (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8)))
              ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8))))[acc.size + (i2 + 1 + 1)]'(by
              rw [hfoldSz]; simp [ByteArray.size_push] at hi ⊢; omega) =
            (tl.foldl (fun a h =>
              (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8)))
              ((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8
                  8))))[((acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
                (UInt8.ofBitVec (h.extractLsb' 8 8))).size + i2]'(by
              rw [hfoldSz]; simp [ByteArray.size_push] at hi ⊢; omega) := by
            simp only [h2]
          rw [hge, hih]
          simp only [hdiv, hmod, List.getElem_cons_succ]
  unfold byteAt bioHalfwordsToBytes
  rw [dite_eq_left (by rw [hfoldSz]; simp; omega)]
  have h0 := hpush ByteArray.empty hws off hoff
  simpa using h0

private theorem bioCodeMatchesImage_of_coreImemLoaded {cid : CoreId} {sh : BioSharedState}
    (hload : coreImemLoaded cid (sh.imems.get cid)) :
    bioCodeMatchesImage cid sh (coreBytes cid) 0#32 := by
  have hsz := coreBytes_size cid
  have hlt1000 := coreTextBytes_lt_0x1000 cid
  have hhw := coreTextHws_len cid
  have hev := coreTextBytes_even cid
  refine ⟨by simp [hsz]; omega, fun off hoff => ?_, fun off hoff => ?_⟩
  · have ha : (0#32 + BitVec.ofNat 32 off).toNat < 4096 := by
      simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    exact Or.inl ha
  · have hltOff : off < coreTextBytes cid := by rwa [hsz] at hoff
    have hidx : off / 2 < coreHwLen cid := by unfold coreHwLen; omega
    have hhwEq := hload (off / 2) hidx
    have haNat : (0#32 + BitVec.ofNat 32 off).toNat = off := by
      simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    have hbyteAt : (byteAt (coreBytes cid) off).toBitVec =
        if off % 2 = 1 then (coreHwAt cid (off / 2)).extractLsb' 8 8
        else (coreHwAt cid (off / 2)).extractLsb' 0 8 := by
      have h1 := byteAt_bioHalfwordsToBytes_local (imgOfCore cid).textHalfwords off
        (by rw [hhw]; unfold coreHwLen; omega)
      change (byteAt (bioHalfwordsToBytes (imgOfCore cid).textHalfwords) off).toBitVec = _
      rw [h1, ← coreHwAt_eq cid (off / 2) hidx]
    have hdiv2 : off / 2 / 2 = off / 4 := by omega
    rw [hdiv2] at hhwEq
    rw [bioReadByte_local_of_imem cid sh (by rw [haNat]; omega), haNat, hbyteAt, ← hhwEq]
    have hmod4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
    rcases hmod4 with hm | hm | hm | hm
    · have h2 : off % 2 = 0 := by omega
      have hd : off / 2 % 2 = 0 := by omega
      simp only [hm, h2, hd, show 8 * 0 = 0 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro j hj; grind
    · have h2 : off % 2 = 1 := by omega
      have hd : off / 2 % 2 = 0 := by omega
      simp only [hm, h2, hd, ↓reduceIte, show 8 * 1 = 8 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro j hj; grind
    · have h2 : off % 2 = 0 := by omega
      have hd : off / 2 % 2 = 1 := by omega
      simp only [hm, h2, hd, ↓reduceIte, show 8 * 2 = 16 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro j hj; grind
    · have h2 : off % 2 = 1 := by omega
      have hd : off / 2 % 2 = 1 := by omega
      simp only [hm, h2, hd, ↓reduceIte, show 8 * 3 = 24 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro j hj; grind

theorem bioImemKrakenRel_mkKrakenState {cid : CoreId} {c : BioCoreState} {im : Imem}
    (hload : coreImemLoaded cid im)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hev : c.pc.toNat % 2 = 0) :
    BioImemKrakenRel cid c im (mkKrakenState cid c im) := by
  intro sh him
  have hdom := imemStackDmem_dom cid im
  have hcode : bioCodeMatchesImage cid sh (coreBytes cid) 0#32 :=
    bioCodeMatchesImage_of_coreImemLoaded (him ▸ hload)
  refine ⟨⟨hnt, hnp, by simp [BitVec.getLsbD, Nat.testBit_zero, hev], rfl,
    fun r hr => bioToKrakenRegs_get c r hr,
    fun a v hv => ?_, bioLocalSramDom_implies_noAliasDom (stackDmemDom_local hdom),
    hcode, stackDmemDom_codeDisj hdom⟩, rfl, rfl⟩
  dsimp only [mkKrakenState] at hv
  rw [Std.ExtHashMap.get?_eq_getElem?] at hv
  unfold imemStackDmem imemRangeMem at hv
  have hle := coreStackWord_lt_1024 cid
  have hbase : 4 * coreStackWord cid = coreStackBase cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  rw [_root_.get?_At _ _ _ (by rw [imemRangeBytes_length]; omega)] at hv
  rcases List.getElem?_eq_some_iff.mp hv with ⟨hlt, hget⟩
  rw [imemRangeBytes_length] at hlt
  have haNat : coreStackBase cid ≤ a.toNat ∧ a.toNat < 0x1000 := by
    have hmem : a ∈ imemStackDmem cid im := by
      unfold imemStackDmem imemRangeMem
      rw [_root_.mem_At_iff, imemRangeBytes_length]
      refine ⟨(a - BitVec.ofNat 32 (4 * coreStackWord cid)).toNat, hlt, ?_⟩
      have hself : BitVec.ofNat 32 (a - BitVec.ofNat 32 (4 * coreStackWord cid)).toNat =
          a - BitVec.ofNat 32 (4 * coreStackWord cid) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
    exact hdom a hmem
  have hsub : (a - BitVec.ofNat 32 (4 * coreStackWord cid)).toNat = a.toNat - 4 *
    coreStackWord cid := by
    have hleA : BitVec.ofNat 32 (4 * coreStackWord cid) ≤ a := by
      rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le hleA]; simp only [BitVec.toNat_ofNat]; omega
  rw [← hget, imemRangeBytes_getElem im (coreStackWord cid) (1024 - coreStackWord cid) _ hlt,
    bioReadByte_local_of_imem cid sh haNat.2, him, hsub]
  rw [show coreStackWord cid + (a.toNat - 4 * coreStackWord cid) / 4 = a.toNat / 4 by omega,
    show (a.toNat - 4 * coreStackWord cid) % 4 = a.toNat % 4 by omega]

theorem bioReg_of_rel {cid : CoreId} {c : BioCoreState} {im : Imem} {ks : MachineState 32}
    (hrel : BioImemKrakenRel cid c im ks) :
    c.trapped = false ∧ c.pendingWb = none ∧ c.pc.toNat % 2 = 0 ∧
    c.pc = ks.pc.toBitVec.setWidth 32 ∧
    (∀ r : Reg, r.toNat < 16 → c.regs.get r = ks.data.regs.get r) ∧
    c.gpioMask = ks.data.regs.get .x26 ∧
    c.eventMask = ks.data.regs.get .x27 := by
  let shBase : BioSharedState := {}
  let sh : BioSharedState := { shBase with imems := shBase.imems.set cid im }
  have him : sh.imems.get cid = im := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
  have hr := hrel sh him
  refine ⟨hr.notTrapped, hr.noPending, ?_, ?_, fun r h => (hr.regsEq r h).symm,
    hr.x26Eq.symm, hr.x27Eq.symm⟩
  · have he := hr.pcEven
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at he
    omega
  · rw [hr.pcEq, int64_setWidth32_zeroExtend]

/-! ## 5. General `[4 * baseWord, 0x1000)` `.rodata` + Stack Kraken Bridge -/

/-- Kraken `Mem 32` covering `[4 * baseWord, 0x1000)` (e.g. `.rodata` + stack). -/
noncomputable def imemRangeDmem (baseWord : Nat) (im : Imem) : Mem 32 :=
  imemRangeMem im baseWord (1024 - baseWord)

/-- Exact complementary frame around `[addr, addr + 4*n)` inside `[4 * baseWord, 0x1000)`. -/
noncomputable def rangeFrame (baseWord : Nat) (im : Imem) (addr : BitVec 32) (n : Nat) :
    Mem 32 → Prop :=
  Eq (imemRangeMem im baseWord (addr.toNat / 4 - baseWord)) ⋆
  Eq (imemRangeMem im (addr.toNat / 4 + n) (1024 - (addr.toNat / 4 + n)))

/-- Kraken `MachineState 32` with `dmem = imemRangeDmem baseWord im`. -/
noncomputable def mkKrakenStateRange (baseWord : Nat) (c : BioCoreState) (im : Imem) :
    MachineState 32 :=
  { data := { regs := bioToKrakenRegs c, dmem := imemRangeDmem baseWord im, csrs := {} },
    pc := Int64.ofBitVec (c.pc.zeroExtend 64) }

theorem imemRangeDmem_dom (baseWord : Nat) (hle : baseWord ≤ 1024) (im : Imem) :
    RangeDmemDom baseWord (imemRangeDmem baseWord im) := by
  intro a ha
  unfold imemRangeDmem imemRangeMem at ha
  rw [_root_.mem_At_iff, imemRangeBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem imemRangeDmem_sep_fe8 (baseWord : Nat) (im : Imem) (addr : BitVec 32)
    (hal : addr.toNat % 4 = 0)
    (hlo : 4 * baseWord ≤ addr.toNat) (hhi : addr.toNat + 32 ≤ 0x1000) :
    imemRangeDmem baseWord im =⋆ fe8At addr (imemReadFe8 im addr) ⋆
      rangeFrame baseWord im addr 8 := by
  have haddrEq : BitVec.ofNat 32 (4 * (addr.toNat / 4)) = addr := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have h1 : 1024 - baseWord =
      (addr.toNat / 4 - baseWord) + (8 + (1024 - (addr.toNat / 4 + 8))) := by omega
  have heq : Eq (imemRangeDmem baseWord im) =
      fe8At addr (imemReadFe8 im addr) ⋆ rangeFrame baseWord im addr 8 := by
    unfold imemRangeDmem rangeFrame
    rw [h1, imemRangeMem_eq_sep im baseWord (addr.toNat / 4 - baseWord)
        (8 + (1024 - (addr.toNat / 4 + 8))) (by omega),
      show baseWord + (addr.toNat / 4 - baseWord) = addr.toNat / 4 by omega,
      imemRangeMem_eq_sep im (addr.toNat / 4) 8 (1024 - (addr.toNat / 4 + 8)) (by omega),
      imemRangeMem_eq_fe8At im (addr.toNat / 4) (by omega), haddrEq,
      Std.ExtHashMap.sep_comm_l]
  rw [← heq]

theorem imemRangeDmem_fe8Readable (baseWord : Nat) (im : Imem) (addr : BitVec 32)
    (hal : addr.toNat % 4 = 0)
    (hlo : 4 * baseWord ≤ addr.toNat) (hhi : addr.toNat + 32 ≤ 0x1000) :
    Fe8Readable (imemRangeDmem baseWord im) addr (imemReadFe8 im addr) :=
  fe8Readable_of_sep (imemRangeDmem_sep_fe8 baseWord im addr hal hlo hhi)

theorem imem_of_rel_fe8At_range {cid : CoreId} {baseWord : Nat}
    {c' : BioCoreState} {im im' : Imem} {ks' : MachineState 32}
    (hrel : BioImemKrakenRel cid c' im' ks')
    (hagBase : imemAgreeOutside im im' baseWord 1024)
    {addr : BitVec 32} {x' : Fe8}
    (hal : addr.toNat % 4 = 0)
    (hlo : 4 * baseWord ≤ addr.toNat) (hhi : addr.toNat + 32 ≤ 0x1000)
    (hsep : ks'.data.dmem =⋆ fe8At addr x' ⋆ rangeFrame baseWord im addr 8) :
    imemReadFe8 im' addr = x' ∧
    imemAgreeOutside im im' (addr.toNat / 4) (addr.toNat / 4 + 8) := by
  have hsep0 := hsep
  unfold fe8At at hsep0
  have hl0 := readWord_eq_of_rel_at hrel hal (by omega) (R := _) (by ecancel)
  have hl1 := readWord_eq_of_rel_at hrel (a := addr + 4#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl2 := readWord_eq_of_rel_at hrel (a := addr + 8#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl3 := readWord_eq_of_rel_at hrel (a := addr + 12#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl4 := readWord_eq_of_rel_at hrel (a := addr + 16#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl5 := readWord_eq_of_rel_at hrel (a := addr + 20#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl6 := readWord_eq_of_rel_at hrel (a := addr + 24#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  have hl7 := readWord_eq_of_rel_at hrel (a := addr + 28#32)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (R := _) (by ecancel)
  constructor
  · unfold imemReadFe8
    rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
  · intro w hw hdisj
    by_cases hltS : w < baseWord
    · exact hagBase w hw (.inl hltS)
    · have hreadRange : ∀ (lo n : Nat) (R : Mem 32 → Prop),
          lo + n ≤ 1024 → lo ≤ w → w < lo + n →
          (ks'.data.dmem =⋆ Eq (imemRangeMem im lo n) ⋆ R) →
          im'.readWord (BitVec.ofNat 10 w) = im.readWord (BitVec.ofNat 10 w) := by
        intro lo n R hfit hleW hltW hsr
        have h1 : n = (w - lo) + (1 + (lo + n - (w + 1))) := by omega
        have hEq : Eq (imemRangeMem im lo n) =
            Eq (imemRangeMem im lo (w - lo)) ⋆
            (Eq ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).At (BitVec.ofNat 32 (4 * w))) ⋆
             Eq (imemRangeMem im (w + 1) (lo + n - (w + 1)))) := by
          have hstep := imemRangeMem_eq_sep im lo (w - lo) (1 + (lo + n - (w + 1))) (by omega)
          rw [← h1, show lo + (w - lo) = w by omega,
            imemRangeMem_eq_sep im w 1 (lo + n - (w + 1)) (by omega)] at hstep
          have h1w : imemRangeMem im w 1 =
              (UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).At (BitVec.ofNat 32 (4 * w)) := by
            change ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 w))).toBytes ++ []).At
              (BitVec.ofNat 32 (4 * w)) = _
            rw [List.append_nil]; rfl
          rwa [h1w] at hstep
        rw [hEq, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l,
          Std.ExtHashMap.sep_assoc] at hsr
        have hval := readWord_eq_of_rel_at hrel (a := BitVec.ofNat 32 (4 * w))
          (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega) hsr
        have hdiv : (BitVec.ofNat 32 (4 * w)).toNat / 4 = w := by
          simp only [BitVec.toNat_ofNat]; omega
        rwa [hdiv] at hval
      unfold rangeFrame at hsep
      rcases hdisj with hL | hR
      · exact hreadRange baseWord (addr.toNat / 4 - baseWord) _
          (by omega) (by omega) (by omega) (by ecancel)
      · exact hreadRange (addr.toNat / 4 + 8) (1024 - (addr.toNat / 4 + 8)) _
          (by omega) (by omega) (by omega) (by ecancel)

theorem bioImemKrakenRel_mkKrakenStateRange {cid : CoreId} {baseWord : Nat}
    {c : BioCoreState} {im : Imem}
    (hge : coreTextBytes cid ≤ 4 * baseWord) (hle : baseWord ≤ 1024)
    (hload : coreImemLoaded cid im)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hev : c.pc.toNat % 2 = 0) :
    BioImemKrakenRel cid c im (mkKrakenStateRange baseWord c im) := by
  intro sh him
  have hdom := imemRangeDmem_dom baseWord hle im
  have hcode : bioCodeMatchesImage cid sh (coreBytes cid) 0#32 :=
    bioCodeMatchesImage_of_coreImemLoaded (him ▸ hload)
  refine ⟨⟨hnt, hnp, by simp [BitVec.getLsbD, Nat.testBit_zero, hev], rfl,
    fun r hr => bioToKrakenRegs_get c r hr,
    fun a v hv => ?_, bioLocalSramDom_implies_noAliasDom (rangeDmemDom_local hdom),
    hcode, rangeDmemDom_codeDisj hge hdom⟩, rfl, rfl⟩
  dsimp only [mkKrakenStateRange] at hv
  rw [Std.ExtHashMap.get?_eq_getElem?] at hv
  unfold imemRangeDmem imemRangeMem at hv
  rw [_root_.get?_At _ _ _ (by rw [imemRangeBytes_length]; omega)] at hv
  rcases List.getElem?_eq_some_iff.mp hv with ⟨hlt, hget⟩
  rw [imemRangeBytes_length] at hlt
  have haNat : 4 * baseWord ≤ a.toNat ∧ a.toNat < 0x1000 := by
    have hmem : a ∈ imemRangeDmem baseWord im := by
      unfold imemRangeDmem imemRangeMem
      rw [_root_.mem_At_iff, imemRangeBytes_length]
      refine ⟨(a - BitVec.ofNat 32 (4 * baseWord)).toNat, hlt, ?_⟩
      have hself : BitVec.ofNat 32 (a - BitVec.ofNat 32 (4 * baseWord)).toNat =
          a - BitVec.ofNat 32 (4 * baseWord) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
    exact hdom a hmem
  have hsub : (a - BitVec.ofNat 32 (4 * baseWord)).toNat = a.toNat - 4 * baseWord := by
    have hleA : BitVec.ofNat 32 (4 * baseWord) ≤ a := by
      rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le hleA]; simp only [BitVec.toNat_ofNat]; omega
  rw [← hget, imemRangeBytes_getElem im baseWord (1024 - baseWord) _ hlt,
    bioReadByte_local_of_imem cid sh haNat.2, him, hsub]
  rw [show baseWord + (a.toNat - 4 * baseWord) / 4 = a.toNat / 4 by omega,
    show (a.toNat - 4 * baseWord) % 4 = a.toNat % 4 by omega]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
