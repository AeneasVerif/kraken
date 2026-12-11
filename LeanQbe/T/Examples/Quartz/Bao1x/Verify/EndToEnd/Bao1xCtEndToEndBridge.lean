/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ICacheCoh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ChipTraceSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipLockstep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd
import LeanQbe.T.Rv32.CtCompileProof
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualPolicy
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtMemEqualDatapath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtAddMulPolicy
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtSpecExBridge
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x CT-3 End-to-End Constant-Time Hardware & Silicon Bridges (Internal)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtEndToEndBridge`)

Private proof-wiring module imported exclusively by `Bao1xCtEndToEnd.lean`. Composes:
- CT-3A (`LeanQbe.T.Rv32.CtCompileProof`): `ctMemEqual32_byteIsConstantTimeAt`,
  `addMul32_byteIsConstantTimeAt`,
- CT-2 (`Bao1xCtRefinesKraken`, `Bao1xCtSpecExBridge`): joint-induction constant-time lockstep
  across VexRiscv core, 11,548-FF whole-chip Quartz RTL, and CEC-verified gate-level silicon,
- CT-3 Policies (`Bao1xCtMemEqualPolicy`, `Bao1xCtAddMulPolicy`): unconditional guard &
  speculative-shadow discharge with ZERO `CoreStepGuard`, ZERO `PipeGhost`, ZERO `SpecExLeakAgree`,

exporting 5 completely Kraken-free & compiler-free end-to-end constant-time hardware/silicon
bridges for `Bao1xCtEndToEnd.lean`!
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 400000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz Elab Backend Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify SramModel CorrectnessSpec Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete Baochip1xRefinesRv32 Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

section PrivateCtBridgeHelpers

open Kraken.RISCV
open Kraken.RISCV.CT
open Std

private def regFileOfCtE2e (r : Fin 32 → BitVec 32) : RegFile 32 where
  X1  := r 1;  X2  := r 2;  X3  := r 3;  X4  := r 4;  X5  := r 5;  X6  := r 6;  X7  := r 7
  X8  := r 8;  X9  := r 9;  X10 := r 10; X11 := r 11; X12 := r 12; X13 := r 13; X14 := r 14
  X15 := r 15; X16 := r 16; X17 := r 17; X18 := r 18; X19 := r 19; X20 := r 20; X21 := r 21
  X22 := r 22; X23 := r 23; X24 := r 24; X25 := r 25; X26 := r 26; X27 := r 27; X28 := r 28
  X29 := r 29; X30 := r 30; X31 := r 31

private theorem regsAgree32_of_regFileOfCtE2e {regs : Fin 32 → BitVec 32}
    (hx0 : regs ⟨0, by decide⟩ = 0#32) : regsAgree32 regs (regFileOfCtE2e regs) := by
  intro r; cases r
  · exact hx0.symm
  all_goals rfl

private def physMemReadBytesE2e (mem : PhysMem) (base : BitVec 32) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (mem (base + BitVec.ofNat 32 i))

private theorem physMemReadBytesE2e_length (mem : PhysMem) (base : BitVec 32) (n : Nat) :
    (physMemReadBytesE2e mem base n).length = n := by
  simp [physMemReadBytesE2e]

private theorem physMemReadBytesE2e_At_eq (mem : PhysMem) (base : BitVec 32) (n : Nat)
    (hn : n ≤ 2 ^ 32) (a : BitVec 32) (b : UInt8)
    (h : ((physMemReadBytesE2e mem base n).At base)[a]? = some b) :
    mem a = b.toBitVec := by
  have hlen : (physMemReadBytesE2e mem base n).length ≤ 2 ^ 32 := by
    rw [physMemReadBytesE2e_length]; exact hn
  rw [get?_At _ base a hlen] at h
  by_cases hlt : (a - base).toNat < n
  · have hlt' : (a - base).toNat < (physMemReadBytesE2e mem base n).length := by
      rw [physMemReadBytesE2e_length]; exact hlt
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at h; subst h
    simp only [physMemReadBytesE2e, List.getElem_map, List.getElem_range, UInt8.toBitVec_ofBitVec]
    have hself : BitVec.ofNat 32 (a - base).toNat = a - base :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a - base).isLt])
    rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
  · have hge : (physMemReadBytesE2e mem base n).length ≤ (a - base).toNat := by
      rw [physMemReadBytesE2e_length]; omega
    rw [List.getElem?_eq_none hge] at h; cases h

private theorem memEmb_At_e2e (base : BitVec 32) (bs : List UInt8)
    (hfit : base.toNat + bs.length < 2 ^ 32) :
    LeanQbe.T.Rv32.MemEmb (bs.At base) (bs.At (base.zeroExtend 64)) := by
  have hlen32 : bs.length ≤ 2 ^ 32 := by omega
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  have hbase64 : (base.zeroExtend 64).toNat = base.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := base.isLt; omega)
  intro k; rw [get?_At bs (base.zeroExtend 64) k hlen64]
  by_cases hk : k.toNat < 2 ^ 32
  · simp only [hk, ↓reduceIte]; rw [get?_At bs base (k.setWidth 32) hlen32]
    have hksw : (k.setWidth 32).toNat = k.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
    by_cases hge : base.toNat ≤ k.toNat
    · have hsub64 : (k - base.zeroExtend 64).toNat = k.toNat - base.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hbase64]; exact hge)), hbase64]
      have hsub32 : (k.setWidth 32 - base).toNat = k.toNat - base.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hksw]; exact hge)), hksw]
      rw [hsub64, hsub32]
    · have hlt : k.toNat < base.toNat := by omega
      have hsub64 : (k - base.zeroExtend 64).toNat ≥ bs.length := by
        rw [BitVec.toNat_sub, hbase64]; omega
      have hsub32 : (k.setWidth 32 - base).toNat ≥ bs.length := by
        rw [BitVec.toNat_sub, hksw]; omega
      rw [List.getElem?_eq_none hsub64, List.getElem?_eq_none hsub32]
  · simp only [hk, ↓reduceIte]
    have hsub64 : (k - base.zeroExtend 64).toNat ≥ bs.length := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hbase64]; have := base.isLt; omega)),
        hbase64]; omega
    rw [List.getElem?_eq_none hsub64]

private theorem memEmb_union_e2e {m1 m2 : _root_.Mem 32} {n1 n2 : _root_.Mem 64}
    (h1 : LeanQbe.T.Rv32.MemEmb m1 n1) (h2 : LeanQbe.T.Rv32.MemEmb m2 n2) :
    LeanQbe.T.Rv32.MemEmb (m1.union m2) (n1.union n2) := by
  intro k
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, h1 k, h2 k]
  by_cases hk : k.toNat < 2 ^ 32
  · simp only [hk, ↓reduceIte, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  · simp only [hk, ↓reduceIte, Option.none_or]

private theorem mem32_union_empty_e2e (m : _root_.Mem 32) : m.union ∅ = m := by
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  change ((∅ : _root_.Mem 32)[k]?.or m[k]?) = m[k]?
  rw [ExtHashMap.getElem?_empty]; rfl

private theorem mem32_inter_empty_e2e (m : _root_.Mem 32) : m.inter ∅ = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  exact absurd hk.2 (by simp)

private theorem memEmb_inj_left_e2e {m1 m2 : _root_.Mem 32} {n : _root_.Mem 64}
    (h1 : LeanQbe.T.Rv32.MemEmb m1 n) (h2 : LeanQbe.T.Rv32.MemEmb m2 n) : m1 = m2 := by
  apply ExtHashMap.ext_getElem?; intro a
  have hlt : (a.zeroExtend 64).toNat < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]; exact a.isLt
  have hsw : (a.zeroExtend 64).setWidth 32 = a := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt a.isLt]
  have e1 := LeanQbe.T.Rv32.memEmb_get?_lt h1 hlt
  have e2 := LeanQbe.T.Rv32.memEmb_get?_lt h2 hlt
  rw [hsw] at e1 e2; exact e1.symm.trans e2

private theorem disjoint_At_of_ranges_e2e {b1 b2 : BitVec 32} {xs ys : List UInt8}
    (h1 : b1.toNat + xs.length < 2 ^ 32) (h2 : b2.toNat + ys.length < 2 ^ 32)
    (hsep : b1.toNat + xs.length ≤ b2.toNat ∨ b2.toNat + ys.length ≤ b1.toNat) :
    (xs.At b1).inter (ys.At b2) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
  rcases ha with ⟨ha1, ha2⟩
  rw [mem_At_iff] at ha1 ha2
  rcases ha1 with ⟨i, hi, rfl⟩; rcases ha2 with ⟨j, hj, heq⟩
  have hNat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
  omega

private theorem union_inter_empty_e2e {a b c : _root_.Mem 32}
    (hac : a.inter c = ∅) (hbc : b.inter c = ∅) : (a.union b).inter c = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  rcases hk with ⟨hab, hc⟩
  have hSome := ExtHashMap.mem_iff_isSome_getElem?.mp hab
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hSome
  cases hkb : b[k]? with
  | some _ =>
    have hb : k ∈ b := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hkb])
    have h : k ∈ b.inter c := by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hb, hc⟩
    rw [hbc] at h; exact absurd h (by simp)
  | none =>
    rw [hkb, Option.none_or] at hSome
    have ha : k ∈ a := ExtHashMap.mem_iff_isSome_getElem?.mpr hSome
    have h : k ∈ a.inter c := by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hc⟩
    rw [hac] at h; exact absurd h (by simp)

private theorem union_sep_left_of_agree_e2e {n : Nat} {a b : _root_.Mem n}
    (hAgree : ∀ (k : BitVec n) (v1 v2 : UInt8), a[k]? = some v1 → b[k]? = some v2 → v1 = v2) :
    ∃ R, (a.union b) =⋆ Eq a ⋆ R := by
  let rest : _root_.Mem n := b.filter (fun k _ => !a.contains k)
  refine ⟨Eq rest, LeanQbe.T.sep_iff.mpr ⟨a, rest, ?_, ?_, rfl, rfl⟩⟩
  · apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hka : k ∈ a
    · have hca : a.contains k = true := ExtHashMap.contains_iff_mem.mpr hka
      have hrest : rest[k]? = none := by simp [rest, hca]
      rw [hrest, Option.none_or]
      obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hka)
      rw [hv1]
      cases hkb : b[k]? with
      | none => rfl
      | some v2 => rw [Option.some_or, hAgree k v1 v2 hv1 hkb]
    · have hca : a.contains k = false := by
        cases h : a.contains k with
        | false => rfl
        | true => exact absurd (ExtHashMap.contains_iff_mem.mp h) hka
      have hrest : rest[k]? = b[k]? := by
        cases hkb : b[k]? with
        | none => simp [rest, hkb]
        | some v2 => simp [rest, hkb, hca]
      rw [hrest]
  · rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have hca : a.contains k = true := ExtHashMap.contains_iff_mem.mpr hk.1
    have hmem := ExtHashMap.mem_iff_isSome_getElem?.mp hk.2
    simp [rest, hca] at hmem

private theorem union_sep_right_of_agree_e2e {n : Nat} {a b : _root_.Mem n}
    (hAgree : ∀ (k : BitVec n) (v1 v2 : UInt8), a[k]? = some v1 → b[k]? = some v2 → v1 = v2) :
    ∃ R, (a.union b) =⋆ Eq b ⋆ R := by
  have hComm : a.union b = b.union a := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hka : a[k]? with
    | none => cases hkb : b[k]? <;> rfl
    | some v1 =>
      cases hkb : b[k]? with
      | none => rfl
      | some v2 => simp [hAgree k v1 v2 hka hkb]
  rw [hComm]
  exact union_sep_left_of_agree_e2e (fun k v1 v2 h1 h2 => (hAgree k v2 v1 h2 h1).symm)

private theorem toBytes4_eq_extract_e2e (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [ UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8),
        UInt8.ofBitVec (v.extractLsb' 16 8), UInt8.ofBitVec (v.extractLsb' 24 8) ] := by
  let b0 : UInt8 := UInt8.ofBitVec (v.extractLsb' 0 8)
  let b1 : UInt8 := UInt8.ofBitVec (v.extractLsb' 8 8)
  let b2 : UInt8 := UInt8.ofBitVec (v.extractLsb' 16 8)
  let b3 : UInt8 := UInt8.ofBitVec (v.extractLsb' 24 8)
  have hof : UInt32.ofBytes [b0, b1, b2, b3] = UInt32.ofBitVec v := by
    apply congrArg UInt32.ofBitVec; apply BitVec.eq_of_toNat_eq
    have hb0 : b0.toNat = v.toNat % 256 := by simp [b0, UInt8.toNat, BitVec.extractLsb'_toNat]
    have hb1 : b1.toNat = (v.toNat / 256) % 256 := by
      simp [b1, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hb2 : b2.toNat = (v.toNat / 65536) % 256 := by
      simp [b2, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hb3 : b3.toNat = (v.toNat / 16777216) % 256 := by
      simp [b3, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hvlt : v.toNat < 2 ^ 32 := v.isLt
    have hsum : Int.ofBytes [b0, b1, b2, b3] = (v.toNat : Int) := by
      simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, hb0, hb1, hb2, hb3]; omega
    rw [hsum, BitVec.toNat_ofInt]
    have hmod : (v.toNat : Int) % ((2 ^ 32 : Nat) : Int) = (v.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
  have htb := UInt32.toBytes_ofBytes [b0, b1, b2, b3] (by simp)
  rw [hof] at htb
  simpa [UInt32.toBytes, List.take] using htb

private theorem readWord32_eq_iff_bytes_e2e (mem : PhysMem) (addr v : BitVec 32) :
    mem.readWord32 addr = v ↔
      mem addr = v.extractLsb' 0 8 ∧ mem (addr + 1#32) = v.extractLsb' 8 8 ∧
      mem (addr + 2#32) = v.extractLsb' 16 8 ∧ mem (addr + 3#32) = v.extractLsb' 24 8 := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi
       simp only [PhysMem.readWord32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; grind)
  · rintro ⟨h0, h1, h2, h3⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [PhysMem.readWord32, h0, h1, h2, h3, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']; grind

private theorem physMemHasWords32_iff_bytesOf_e2e (mem : PhysMem) :
    ∀ (xs : List (BitVec 32)) (base : BitVec 32),
      base.toNat + 4 * xs.length < 2 ^ 32 →
      (PhysMemHasWords32 mem base xs ↔
        ∀ (a : BitVec 32) (b : UInt8),
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At base)[a]? = some b →
            mem a = b.toBitVec)
  | [], base, _ => by
    constructor
    · intro _ a b hab
      have hnot : a ∉ ([] : List UInt8).At base := by
        rw [mem_At_iff]; rintro ⟨_, hi, _⟩; cases hi
      change (([] : List UInt8).At base)[a]? = some b at hab
      rw [ExtHashMap.getElem?_eq_none hnot] at hab; cases hab
    · intro _ i hi; cases hi
  | x :: xs, base, hbound => by
    have hbytes : LeanQbe.T.bytesOf (t := LeanQbe.T.i32) (x :: xs) =
        Int.toBytes 4 x.toInt ++ LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs := rfl
    have hlen1 : (Int.toBytes 4 x.toInt).length = 4 := by simp [toBytes4_eq_extract_e2e]
    have hlen2 : (LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).length = 4 * xs.length := by
      have hb : LeanQbe.T.i32.bytes = 4 := rfl
      simpa [hb] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
    have hAt : (LeanQbe.T.bytesOf (t := LeanQbe.T.i32) (x :: xs)).At base =
        ((Int.toBytes 4 x.toInt).At base).union
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32)) := by
      rw [hbytes, List.At_append _ _ _ (by rw [hlen1, hlen2]; simp at hbound; omega), hlen1]
    have hbase4 : (base + 4#32).toNat + 4 * xs.length < 2 ^ 32 := by
      simp only [List.length_cons] at hbound; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ih := physMemHasWords32_iff_bytesOf_e2e mem xs (base + 4#32) hbase4
    have hReadHead : mem.readWord32 base = x ↔
        ∀ (a : BitVec 32) (b : UInt8), ((Int.toBytes 4 x.toInt).At base)[a]? = some b →
          mem a = b.toBitVec := by
      rw [readWord32_eq_iff_bytes_e2e, toBytes4_eq_extract_e2e]
      let bs : List UInt8 :=
        [UInt8.ofBitVec (x.extractLsb' 0 8), UInt8.ofBitVec (x.extractLsb' 8 8),
         UInt8.ofBitVec (x.extractLsb' 16 8), UInt8.ofBitVec (x.extractLsb' 24 8)]
      constructor
      · rintro ⟨h0, h1, h2, h3⟩ a b hab
        rw [get?_At bs base a (by simp [bs])] at hab
        have hself : BitVec.ofNat 32 (a - base).toNat = a - base :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a - base).isLt])
        have haEq : base + BitVec.ofNat 32 (a - base).toNat = a := by
          rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
        rcases hcase : (a - base).toNat with _ | _ | _ | _ | k
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h0
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h1
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h2
        · rw [hcase] at hab haEq; simp [bs] at hab; subst hab; simpa [← haEq] using h3
        · rw [hcase] at hab; simp [bs] at hab
      · intro h
        have hget : ∀ (j : Nat) (hj : j < 4),
            mem (base + BitVec.ofNat 32 j) = (bs[j]'(by simpa [bs] using hj)).toBitVec := by
          intro j hj; apply h
          have hg := get?_At_idx bs base j (by omega) (by simp [bs])
          rw [ExtHashMap.get?_eq_getElem?] at hg
          rw [hg, List.getElem?_eq_getElem (by simpa [bs] using hj)]
        exact ⟨by simpa [bs, BitVec.add_zero] using hget 0 (by decide),
          by simpa [bs] using hget 1 (by decide),
          by simpa [bs] using hget 2 (by decide),
          by simpa [bs] using hget 3 (by decide)⟩
    have hConsIff : PhysMemHasWords32 mem base (x :: xs) ↔
        mem.readWord32 base = x ∧ PhysMemHasWords32 mem (base + 4#32) xs := by
      constructor
      · intro h; refine ⟨by simpa [BitVec.add_zero] using h 0 (Nat.zero_lt_succ _), fun i hi => ?_⟩
        have hEq : base + 4#32 + BitVec.ofNat 32 (4 * i) =
            base + BitVec.ofNat 32 (4 * (i + 1)) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hEq]; exact h (i + 1) (Nat.succ_lt_succ hi)
      · rintro ⟨h0, htl⟩ i hi
        cases i with
        | zero => simpa [BitVec.add_zero] using h0
        | succ k =>
          have hEq : base + BitVec.ofNat 32 (4 * (k + 1)) =
              base + 4#32 + BitVec.ofNat 32 (4 * k) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hEq]; exact htl k (Nat.lt_of_succ_lt_succ hi)
    rw [hConsIff, hReadHead, ih, hAt]
    constructor
    · rintro ⟨h1, h2⟩ a b hab
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
      cases hr : ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32))[a]? with
      | some b2 => rw [hr, Option.some_or, Option.some.injEq] at hab; subst hab; exact h2 a b2 hr
      | none => rw [hr, Option.none_or] at hab; exact h1 a b hab
    · intro hAll
      have hDisj : ((Int.toBytes 4 x.toInt).At base).inter
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32)) = ∅ :=
        disjoint_At_of_ranges_e2e (by rw [hlen1]; simp at hbound; omega) (by rw [hlen2]; omega)
          (Or.inl (by
            rw [hlen1, BitVec.toNat_add, BitVec.toNat_ofNat]
            simp only [List.length_cons] at hbound; omega))
      refine ⟨fun a b hab => hAll a b ?_, fun a b hab => hAll a b ?_⟩
      · rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
        have hnone : ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32))[a]? = none := by
          have ha1 : a ∈ (Int.toBytes 4 x.toInt).At base :=
            ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hab])
          cases hr : ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32))[a]? with
          | none => rfl
          | some _ =>
            have ha2 : a ∈ (LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32) :=
              ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hr])
            have hIn : a ∈ ((Int.toBytes 4 x.toInt).At base).inter
                ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (base + 4#32)) := by
              rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha1, ha2⟩
            rw [hDisj] at hIn; exact absurd hIn (by simp)
        rw [hnone, Option.none_or]; exact hab
      · rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hab, Option.some_or]

/-- Construct a valid `Rv32SmoothSec CtMemEqual32Sec` for `ctMemEqual32_byteIsConstantTimeAt`. -/
private theorem ctMemEqual32_ct_sec_setup
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat) (xs ys : List (BitVec 32))
    (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen : xs.length = n) (hYLen : ys.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hXMem0 : PhysMemHasWords32 mem0 xPtr xs) (hYMem0 : PhysMemHasWords32 mem0 yPtr ys)
    (hX0 : regs0 ⟨0, by decide⟩ = 0#32) (hRa : regs0 ⟨1, by decide⟩ = ra)
    (hSp : regs0 ⟨2, by decide⟩ = sp0) (hA0 : regs0 ⟨10, by decide⟩ = xPtr)
    (hA1 : regs0 ⟨11, by decide⟩ = yPtr) (hA2 : regs0 ⟨12, by decide⟩ = BitVec.ofNat 32 n) :
    let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
      ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
    ∃ sec : LeanQbe.T.Rv32.Rv32SmoothSec CtMemEqual32Sec,
      sec.srcSec.xs = xs ∧ sec.srcSec.ys = ys ∧ sec.codeMem = ∅ ∧
      sec.s.regs = regFileOfCtE2e regs0 ∧
      sec.srcSec.m =
        ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (xPtr.zeroExtend 64)).union
          ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys).At (yPtr.zeroExtend 64)) ∧
      CtMemEqual32Valid pub.srcPub sec.srcSec ∧
      LeanQbe.T.Rv32.MemEmb sec.m32 sec.srcSec.m ∧
      LeanQbe.T.Rv32.Rv32ArgsIn (as := [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i32])
        sec.s.regs (pub.srcPub.xPtr, pub.srcPub.yPtr, BitVec.ofNat 32 pub.srcPub.n, ()) ∧
      sec.s.regs.get .ra = ra ∧ sec.s.regs.get .sp = pub.sp0 ∧
      pub.sp0.toNat % 16 = 0 ∧ ctMemEqual32StackBound ≤ pub.sp0.toNat ∧
      (sec.s.dmem =⋆
        Eq sec.m32 ⋆ Stack.Reserve ctMemEqual32StackBound pub.sp0 ⋆ Std.ExtHashMap.emp) ∧
      sec.s.dmem.inter sec.codeMem = ∅ ∧
      regsAgree32 regs0 sec.s.regs ∧
      memAgrees32 mem0 (sec.s.dmem.union sec.codeMem) ∧
      KrakenDmemInM2 ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
        Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
  let xBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let yBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys
  have hXBsLen : xBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [xBs, hb, hXLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
  have hYBsLen : yBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [yBs, hb, hYLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) ys
  let xMem32 : _root_.Mem 32 := xBs.At xPtr
  let yMem32 : _root_.Mem 32 := yBs.At yPtr
  let m32 : _root_.Mem 32 := xMem32.union yMem32
  let xMem64 : _root_.Mem 64 := xBs.At (xPtr.zeroExtend 64)
  let yMem64 : _root_.Mem 64 := yBs.At (yPtr.zeroExtend 64)
  let m64 : _root_.Mem 64 := xMem64.union yMem64
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 ctMemEqual32StackBound
  let stackBs : List UInt8 := physMemReadBytesE2e mem0 stackBase ctMemEqual32StackBound
  let stackMem : _root_.Mem 32 := stackBs.At stackBase
  let kdmem : _root_.Mem 32 := m32.union stackMem
  let kregs : RegFile 32 := regFileOfCtE2e regs0
  let kdata : MachineData 32 := { regs := kregs, dmem := kdmem }
  let sec : LeanQbe.T.Rv32.Rv32SmoothSec CtMemEqual32Sec :=
    { s := kdata, m32 := m32, codeMem := ∅, srcSec := ⟨xs, ys, m64⟩ }
  have hStackLen : stackBs.length = ctMemEqual32StackBound :=
    physMemReadBytesE2e_length mem0 stackBase ctMemEqual32StackBound
  have hStackBaseNat : stackBase.toNat = sp0.toNat - ctMemEqual32StackBound := by
    dsimp only [stackBase]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  have hXNw := hXM2.no_wrap; have hYNw := hYM2.no_wrap; have hStackNw := hStackM2.no_wrap
  have hDisjX : xMem32.inter stackMem = ∅ :=
    disjoint_At_of_ranges_e2e (by rw [hXBsLen]; omega) (by rw [hStackLen]; omega)
      (by rw [hXBsLen, hStackLen, hStackBaseNat]
          exact hXDisj.elim Or.inl (fun h => Or.inr (by omega)))
  have hDisjY : yMem32.inter stackMem = ∅ :=
    disjoint_At_of_ranges_e2e (by rw [hYBsLen]; omega) (by rw [hStackLen]; omega)
      (by rw [hYBsLen, hStackLen, hStackBaseNat]
          exact hYDisj.elim Or.inl (fun h => Or.inr (by omega)))
  have hDisj : m32.inter stackMem = ∅ := union_inter_empty_e2e hDisjX hDisjY
  have hxMem0 : ∀ (a : BitVec 32) (b : UInt8), xMem32[a]? = some b → mem0 a = b.toBitVec :=
    (physMemHasWords32_iff_bytesOf_e2e mem0 xs xPtr (by omega)).mp hXMem0
  have hyMem0 : ∀ (a : BitVec 32) (b : UInt8), yMem32[a]? = some b → mem0 a = b.toBitVec :=
    (physMemHasWords32_iff_bytesOf_e2e mem0 ys yPtr (by omega)).mp hYMem0
  have hMem0 : memAgrees32 mem0 kdmem := by
    intro a b hab
    rw [ExtHashMap.get?_eq_getElem?] at hab
    change (m32.union stackMem)[a]? = some b at hab
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
    cases h2 : stackMem[a]? with
    | some b2 =>
      rw [h2, Option.some_or, Option.some.injEq] at hab; subst hab
      exact physMemReadBytesE2e_At_eq mem0 stackBase ctMemEqual32StackBound (by decide) a b2 h2
    | none =>
      rw [h2, Option.none_or] at hab
      change (xMem32.union yMem32)[a]? = some b at hab
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
      cases hy : yMem32[a]? with
      | some by_ =>
        rw [hy, Option.some_or, Option.some.injEq] at hab; subst hab; exact hyMem0 a by_ hy
      | none => rw [hy, Option.none_or] at hab; exact hxMem0 a b hab
  have hDom0 : KrakenDmemInM2 ⟨{ kdata with dmem := kdmem.union ∅ },
      Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
    intro a ha
    rw [mem32_union_empty_e2e, ExtHashMap.get?_eq_getElem?] at ha
    change (m32.union stackMem)[a]? ≠ none at ha
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at ha
    cases h2 : stackMem[a]? with
    | some _ =>
      have hm2 : a ∈ stackMem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h2])
      rw [mem_At_iff] at hm2; rcases hm2 with ⟨i, hi, rfl⟩
      rw [hStackLen] at hi; exact hStackM2.offset_inM2 (by change i < 96 at hi; omega)
    | none =>
      rw [h2, Option.none_or] at ha
      change (xMem32.union yMem32)[a]? ≠ none at ha
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at ha
      cases hy : yMem32[a]? with
      | some _ =>
        have hmY : a ∈ yMem32 := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hy])
        rw [mem_At_iff] at hmY; rcases hmY with ⟨i, hi, rfl⟩
        rw [hYBsLen] at hi; exact hYM2.offset_inM2 hi
      | none =>
        rw [hy, Option.none_or] at ha
        have hmX : a ∈ xMem32 :=
          ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr ha)
        rw [mem_At_iff] at hmX; rcases hmX with ⟨i, hi, rfl⟩
        rw [hXBsLen] at hi; exact hXM2.offset_inM2 hi
  have hembX := memEmb_At_e2e xPtr xBs (by rw [hXBsLen]; omega)
  have hembY := memEmb_At_e2e yPtr yBs (by rw [hYBsLen]; omega)
  have hemb0 := memEmb_union_e2e hembX hembY
  have hAgree64 : ∀ (k : BitVec 64) (v1 v2 : UInt8),
      xMem64[k]? = some v1 → yMem64[k]? = some v2 → v1 = v2 := by
    intro k v1 v2 h1 h2
    by_cases hk : k.toNat < 2 ^ 32
    · have e1 := LeanQbe.T.Rv32.memEmb_get?_lt hembX hk
      have e2 := LeanQbe.T.Rv32.memEmb_get?_lt hembY hk
      rw [h1] at e1; rw [h2] at e2
      exact UInt8.toBitVec_inj.mp
        ((hxMem0 (k.setWidth 32) v1 e1.symm).symm.trans (hyMem0 (k.setWidth 32) v2 e2.symm))
    · have e1 := hembX k; simp only [hk, ↓reduceIte] at e1; rw [e1] at h1; cases h1
  have hxSep : ∃ Rx, m64 =⋆ LeanQbe.T.array (t := LeanQbe.T.i32) (xPtr.zeroExtend 64) xs ⋆ Rx := by
    obtain ⟨Rx, hRx⟩ := union_sep_left_of_agree_e2e hAgree64
    obtain ⟨m1, m2, hmEq, hDisjM, hm1, hm2⟩ := LeanQbe.T.sep_iff.mp hRx; subst hm1
    exact ⟨Rx, LeanQbe.T.sep_iff.mpr ⟨xMem64, m2, hmEq, hDisjM,
      LeanQbe.T.array_bytes (t := LeanQbe.T.i32) (xPtr.zeroExtend 64) xs (by
        show 4 * xs.length ≤ 2 ^ 64; omega), hm2⟩⟩
  have hySep : ∃ Ry, m64 =⋆ LeanQbe.T.array (t := LeanQbe.T.i32) (yPtr.zeroExtend 64) ys ⋆ Ry := by
    obtain ⟨Ry, hRy⟩ := union_sep_right_of_agree_e2e hAgree64
    obtain ⟨m1, m2, hmEq, hDisjM, hm1, hm2⟩ := LeanQbe.T.sep_iff.mp hRy; subst hm1
    exact ⟨Ry, LeanQbe.T.sep_iff.mpr ⟨yMem64, m2, hmEq, hDisjM,
      LeanQbe.T.array_bytes (t := LeanQbe.T.i32) (yPtr.zeroExtend 64) ys (by
        show 4 * ys.length ≤ 2 ^ 64; omega), hm2⟩⟩
  have hxB64 : (xPtr.zeroExtend 64).toNat + 4 * n < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := xPtr.isLt; omega : xPtr.toNat < 2 ^ 64)]; exact hXNw
  have hyB64 : (yPtr.zeroExtend 64).toNat + 4 * n < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := yPtr.isLt; omega : yPtr.toNat < 2 ^ 64)]; exact hYNw
  refine ⟨sec, rfl, rfl, rfl, rfl, rfl, ⟨hXLen, hYLen, hxB64, hyB64, hxSep, hySep⟩, hemb0,
    ⟨congrArg (fun x : BitVec 32 => x.zeroExtend 64) hA0.symm,
     congrArg (fun x : BitVec 32 => x.zeroExtend 64) hA1.symm, hA2, trivial⟩,
    hRa, hSp, hSp16, hSpBound, ?_, mem32_inter_empty_e2e _, regsAgree32_of_regFileOfCtE2e hX0,
    by dsimp only [sec, kdata]; rw [mem32_union_empty_e2e]; exact hMem0, hDom0⟩
  dsimp only [sec, kdata]; rw [Std.ExtHashMap.sep_emp]
  exact LeanQbe.T.sep_iff.mpr ⟨m32, stackMem, rfl, hDisj, rfl, ⟨stackBs, hStackLen, rfl⟩⟩

private theorem ctMemEqual32_ct_extract_post
    {xPtr yPtr sp0 : BitVec 32} {n : Nat} {xs ys : List (BitVec 32)}
    {regs0 regsT : Fin 32 → BitVec 32} {mem0 memT : PhysMem}
    {ks_f : MachineState 32}
    (hXLen : xs.length = n) (hYLen : ys.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXMem0 : PhysMemHasWords32 mem0 xPtr xs) (hYMem0 : PhysMemHasWords32 mem0 yPtr ys)
    (hSp : regs0 ⟨2, by decide⟩ = sp0)
    (hP : ks_f.data.regs.get .a0 = (if xs == ys then 1#32 else 0#32) ∧
      LeanQbe.T.Rv32.Rv32Restored (regFileOfCtE2e regs0) ks_f.data.regs ∧
      ∃ d' m32',
        ks_f.data.dmem = d'.union ∅ ∧ d'.inter ∅ = ∅ ∧
        LeanQbe.T.Rv32.MemEmb m32'
          (((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs).At (xPtr.zeroExtend 64)).union
            ((LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys).At (yPtr.zeroExtend 64))) ∧
        (d' =⋆ Eq m32' ⋆ Stack.Reserve ctMemEqual32StackBound sp0 ⋆ Std.ExtHashMap.emp))
    (hRegsT : regsAgree32 regsT ks_f.data.regs) (hMemT : memAgrees32 memT ks_f.data.dmem) :
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = (if xs == ys then 1#32 else 0#32) ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) ∧
    PhysMemHasWords32 memT xPtr xs ∧ PhysMemHasWords32 memT yPtr ys := by
  rcases hP with ⟨ha0K, hrest, d', m32', hdmemEq, _, hemb', hd'⟩
  let xBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let yBs := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) ys
  have hXBsLen : xBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [xBs, hb, hXLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
  have hYBsLen : yBs.length = 4 * n := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [yBs, hb, hYLen] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) ys
  have hXNw := hXM2.no_wrap; have hYNw := hYM2.no_wrap
  have hemb0 := memEmb_union_e2e
    (memEmb_At_e2e xPtr xBs (by rw [hXBsLen]; omega))
    (memEmb_At_e2e yPtr yBs (by rw [hYBsLen]; omega))
  have hm32Eq : m32' = (xBs.At xPtr).union (yBs.At yPtr) := memEmb_inj_left_e2e hemb' hemb0
  subst hm32Eq
  have hxMem0 := (physMemHasWords32_iff_bytesOf_e2e mem0 xs xPtr (by omega)).mp hXMem0
  have hyMem0 := (physMemHasWords32_iff_bytesOf_e2e mem0 ys yPtr (by omega)).mp hYMem0
  rw [mem32_union_empty_e2e] at hdmemEq; rw [Std.ExtHashMap.sep_emp] at hd'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hRegsT .zero; change 0#32 = regsT ⟨0, by decide⟩ at h; exact h.symm
  · have h := hRegsT .a0; change ks_f.data.regs.get .a0 = regsT ⟨10, by decide⟩ at h
    rw [← h, ha0K]
  · have h := hRegsT .sp; change ks_f.data.regs.get .sp = regsT ⟨2, by decide⟩ at h
    rw [← h, hrest.1]; exact hSp
  · intro r hr
    have hmap : calleeSavedRegs = LeanQbe.T.Rv32.calleeSaved.map Reg.toFin := rfl
    rw [hmap, List.mem_map] at hr; rcases hr with ⟨kr, hkr, rfl⟩
    have h0 : (regFileOfCtE2e regs0).get kr = regs0 kr.toFin := by
      cases kr <;> first | rfl | simp [LeanQbe.T.Rv32.calleeSaved] at hkr
    rw [← hRegsT kr, hrest.2 kr hkr, h0]
  · rw [physMemHasWords32_iff_bytesOf_e2e memT xs xPtr (by omega)]
    intro a b hab
    have hm : ((xBs.At xPtr).union (yBs.At yPtr))[a]? = some b := by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      cases hy : (yBs.At yPtr)[a]? with
      | none => rw [Option.none_or]; exact hab
      | some by_ =>
        rw [Option.some_or]
        have hEq : by_ = b := UInt8.toBitVec_inj.mp ((hyMem0 a by_ hy).symm.trans (hxMem0 a b hab))
        rw [hEq]
    have hkd : ks_f.data.dmem[a]? = some b := by
      rw [hdmemEq]; exact LeanQbe.T.Rv32.mem32_get?_of_union hm hd'
    rw [← ExtHashMap.get?_eq_getElem?] at hkd; exact hMemT a b hkd
  · rw [physMemHasWords32_iff_bytesOf_e2e memT ys yPtr (by omega)]
    intro a b hab
    have hm : ((xBs.At xPtr).union (yBs.At yPtr))[a]? = some b := by
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hab, Option.some_or]
    have hkd : ks_f.data.dmem[a]? = some b := by
      rw [hdmemEq]; exact LeanQbe.T.Rv32.mem32_get?_of_union hm hd'
    rw [← ExtHashMap.get?_eq_getElem?] at hkd; exact hMemT a b hkd

private theorem addMul32_ct_sec_setup
    (baseAddr ra sp0 a b c : BitVec 32) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : addMul32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 addMul32StackBound) addMul32StackBound)
    (hX0 : regs0 ⟨0, by decide⟩ = 0#32) (hRa : regs0 ⟨1, by decide⟩ = ra)
    (hSp : regs0 ⟨2, by decide⟩ = sp0) (hA0 : regs0 ⟨10, by decide⟩ = a)
    (hA1 : regs0 ⟨11, by decide⟩ = b) (hA2 : regs0 ⟨12, by decide⟩ = c) :
    let pub : LeanQbe.T.Rv32.Rv32SmoothPub Unit := ⟨sp0, ()⟩
    ∃ sec : LeanQbe.T.Rv32.Rv32SmoothSec LeanQbe.T.Rv32.AddMul32Sec,
      sec.srcSec.a = a ∧ sec.srcSec.b = b ∧ sec.srcSec.c = c ∧ sec.codeMem = ∅ ∧
      sec.s.regs = regFileOfCtE2e regs0 ∧
      LeanQbe.T.Rv32.MemEmb sec.m32 sec.srcSec.m ∧
      LeanQbe.T.Rv32.Rv32ArgsIn (as := [LeanQbe.T.i32, LeanQbe.T.i32, LeanQbe.T.i32])
        sec.s.regs (sec.srcSec.a, sec.srcSec.b, sec.srcSec.c, ()) ∧
      sec.s.regs.get .ra = ra ∧ sec.s.regs.get .sp = pub.sp0 ∧
      pub.sp0.toNat % 16 = 0 ∧ addMul32StackBound ≤ pub.sp0.toNat ∧
      (sec.s.dmem =⋆
        Eq sec.m32 ⋆ Stack.Reserve addMul32StackBound pub.sp0 ⋆ Std.ExtHashMap.emp) ∧
      sec.s.dmem.inter sec.codeMem = ∅ ∧
      regsAgree32 regs0 sec.s.regs ∧
      memAgrees32 mem0 (sec.s.dmem.union sec.codeMem) ∧
      KrakenDmemInM2 ⟨{ sec.s with dmem := sec.s.dmem.union sec.codeMem },
        Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 addMul32StackBound
  let stackBs : List UInt8 := physMemReadBytesE2e mem0 stackBase addMul32StackBound
  let kdmem : _root_.Mem 32 := stackBs.At stackBase
  let kregs : RegFile 32 := regFileOfCtE2e regs0
  let kdata : MachineData 32 := { regs := kregs, dmem := kdmem }
  let sec : LeanQbe.T.Rv32.Rv32SmoothSec LeanQbe.T.Rv32.AddMul32Sec :=
    { s := kdata, m32 := ∅, codeMem := ∅, srcSec := ⟨a, b, c, ∅⟩ }
  have hStackLen : stackBs.length = addMul32StackBound :=
    physMemReadBytesE2e_length mem0 stackBase addMul32StackBound
  have hMem0 : memAgrees32 mem0 kdmem := fun addr b hab => by
    rw [ExtHashMap.get?_eq_getElem?] at hab
    exact physMemReadBytesE2e_At_eq mem0 stackBase addMul32StackBound (by decide) addr b hab
  have hDom0 : KrakenDmemInM2 ⟨{ kdata with dmem := kdmem.union ∅ },
      Int64.ofBitVec (baseAddr.zeroExtend 64)⟩ := by
    intro addr hne
    rw [mem32_union_empty_e2e, ExtHashMap.get?_eq_getElem?] at hne
    have hMem : addr ∈ stackBs.At stackBase :=
      ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr hne)
    rw [mem_At_iff] at hMem; rcases hMem with ⟨i, hi, rfl⟩
    rw [hStackLen] at hi; exact hStackM2.offset_inM2 hi
  have heqEmp : (Eq (∅ : _root_.Mem 32)) = Std.ExtHashMap.emp :=
    funext fun m => propext ⟨fun h => LeanQbe.T.emp_iff.mpr h.symm,
      fun h => (LeanQbe.T.emp_iff.mp h).symm⟩
  refine ⟨sec, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [sec],
    ⟨hA0, hA1, hA2, trivial⟩, hRa, hSp, hSp16, hSpBound, ?_, mem32_inter_empty_e2e _,
    regsAgree32_of_regFileOfCtE2e hX0,
    by dsimp only [sec, kdata]; rw [mem32_union_empty_e2e]; exact hMem0, hDom0⟩
  dsimp only [sec, kdata]; rw [Std.ExtHashMap.sep_emp, heqEmp, Std.ExtHashMap.emp_sep]
  exact ⟨stackBs, hStackLen, rfl⟩

private theorem addMul32_ct_extract_post
    {a b c sp0 : BitVec 32} {regs0 regsT : Fin 32 → BitVec 32} {ks_f : MachineState 32}
    (hSp : regs0 ⟨2, by decide⟩ = sp0)
    (hP : ks_f.data.regs.get .a0 = a * b + c ∧
      LeanQbe.T.Rv32.Rv32Restored (regFileOfCtE2e regs0) ks_f.data.regs)
    (hRegsT : regsAgree32 regsT ks_f.data.regs) :
    regsT ⟨0, by decide⟩ = 0#32 ∧
    regsT ⟨10, by decide⟩ = a * b + c ∧
    regsT ⟨2, by decide⟩ = sp0 ∧
    (∀ r ∈ calleeSavedRegs, regsT r = regs0 r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hRegsT .zero; change 0#32 = regsT ⟨0, by decide⟩ at h; exact h.symm
  · have h := hRegsT .a0; change ks_f.data.regs.get .a0 = regsT ⟨10, by decide⟩ at h
    rw [← h, hP.1]
  · have h := hRegsT .sp; change ks_f.data.regs.get .sp = regsT ⟨2, by decide⟩ at h
    rw [← h, hP.2.1]; exact hSp
  · intro r hr
    have hmap : calleeSavedRegs = LeanQbe.T.Rv32.calleeSaved.map Reg.toFin := rfl
    rw [hmap, List.mem_map] at hr; rcases hr with ⟨kr, hkr, rfl⟩
    have h0 : (regFileOfCtE2e regs0).get kr = regs0 kr.toFin := by
      cases kr <;> first | rfl | simp [LeanQbe.T.Rv32.calleeSaved] at hkr
    rw [← hRegsT kr, hP.2.2 kr hkr, h0]

end PrivateCtBridgeHelpers

/-! ## Exported 100% Kraken-Free End-to-End Constant-Time Hardware & Silicon Bridges -/

public section

theorem ctMemEqual32_ct_vexCore_bridge
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (vs₁ vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.VexCoreIn.interp) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen₁ : xs₁.length = n) (hYLen₁ : ys₁.length = n)
    (hXLen₂ : xs₂.length = n) (hYLen₂ : ys₂.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hRun₁ : Bao1xVexCoreRun ctMemEqual32Bytes baseAddr ra vs₁ env₁ inps₁ t₁)
    (hRun₂ : Bao1xVexCoreRun ctMemEqual32Bytes baseAddr ra vs₂ env₂ inps₂ t₂)
    (hPub0 : Bao1xCtVexPubInit (vs₁ 0) (vs₂ 0) (env₁ 0) (env₂ 0))
    (hPubIn : Bao1xCtVexPubInputsEq vs₁ vs₂ env₁ env₂ inps₁ inps₂ (min t₁ t₂))
    (hDbgRstEq : ∀ k < min t₁ t₂, qget((inps₁ k) .debugReset) = qget((inps₂ k) .debugReset))
    (hXMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem) xPtr xs₁)
    (hYMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem) yPtr ys₁)
    (hXMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem) xPtr xs₂)
    (hYMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem) yPtr ys₂)
    (hX0₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₁ : (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n)
    (hX0₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₂ : (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n) :
    let out₁ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
    let out₂ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
    let regs₁0 := qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1
    let regs₁T := qvecGet (cpuRegFile qget((vs₁ t₁).1 .cpuAclk)).2.2.1
    let mem₁T  := applyPendingDbusWrites (cpuDbusAxi qget((vs₁ t₁).1 .cpuAclk)) (env₁ t₁).extMem
    let regs₂0 := qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1
    let regs₂T := qvecGet (cpuRegFile qget((vs₂ t₂).1 .cpuAclk)).2.2.1
    let mem₂T  := applyPendingDbusWrites (cpuDbusAxi qget((vs₂ t₂).1 .cpuAclk)) (env₂ t₂).extMem
    t₁ = t₂ ∧
    coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ ∧
    (∃ (hwCycles : Nat) (hwObs : List CoreTimingObs),
      t₁ = hwCycles ∧ t₂ = hwCycles ∧
      coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ = hwObs ∧
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ = hwObs) ∧
    (DebugAclkIdle qget((vs₁ t₁).1 .debugAclk) ∧ (env₁ t₁).codeMem = (env₁ 0).codeMem ∧
     regs₁T ⟨0, by decide⟩ = 0#32 ∧ regs₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     regs₁T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₁T r = regs₁0 r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget((vs₂ t₂).1 .debugAclk) ∧ (env₂ t₂).codeMem = (env₂ 0).codeMem ∧
     regs₂T ⟨0, by decide⟩ = 0#32 ∧ regs₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     regs₂T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₂T r = regs₂0 r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) := by
  have hFit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCode.1
  have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
  have hM2Img : InM2Aperture baseAddr ctMemEqual32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.ctMemEqual32_byteIsConstantTimeAt baseAddr ra
    (fun _ _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
    ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
  obtain ⟨sec₁, hXs₁, hYs₁, hCm₁, hRg₁, hM64₁, hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ _ _
      hSp16 hSpBound hStackM2 hXLen₁ hYLen₁ hXM2 hYM2 hXDisj hYDisj hXMem₁ hYMem₁
      hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, hXs₂, hYs₂, hCm₂, hRg₂, hM64₂, hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₂ ys₂ _ _
      hSp16 hSpBound hStackM2 hXLen₂ hYLen₂ hXM2 hYM2 hXDisj hYDisj hXMem₂ hYMem₂
      hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := bao1xVexCore_ct_joint_lockstep_specInv Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x
    ctMemEqual32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₁ hKRa₁)
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₂ hKRa₂)
    (CtMemPairSpecInv baseAddr)
    (fun _ _ _ _ _ _ hC₁ _ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂ hR₁ hR₂ =>
      ctMemPairSpecInv_init hC₁ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂
        (by have := (hR₁ .sp).symm.trans (hKSp₁.trans (hKSp₂.symm.trans (hR₂ .sp))); exact this))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂
        hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂ hCm₁ hStt₁
        hCm₂ hStt₂ =>
      ctMemPairSpecInv_preserve hM2P hCode.2.1 hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂
        hSp₁ hSp₂ hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂
        hCm₁ hStt₁ hCm₂ hStt₂)
    (fun _ _ _ _ _ hStg hF₁ hSp₁ _ hPair =>
      ctMemEqual32_specEx_of_pairInv hM2P hCode.2.1 hCode.2.2.2 hStg hF₁ hSp₁ hPair)
    vs₁ vs₂ env₁ env₂ inps₁ inps₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hPubIn hDbgRstEq hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hCd₁, hCd₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, hMmT₁, _, hRgT₂, hMmT₂, _⟩⟩
  rw [hXs₁, hYs₁, hCm₁, hRg₁, hM64₁] at hP₁
  rw [hXs₂, hYs₂, hCm₂, hRg₂, hM64₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩ :=
    ctMemEqual32_ct_extract_post hXLen₁ hYLen₁ hXM2 hYM2 hXMem₁ hYMem₁ hSp₁ hP₁ hRgT₁ hMmT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩ :=
    ctMemEqual32_ct_extract_post hXLen₂ hYLen₂ hXM2 hYM2 hXMem₂ hYMem₂ hSp₂ hP₂ hRgT₂ hMmT₂
  exact ⟨htEq, hObsEq, ⟨t₁, _, rfl, htEq.symm, rfl, hObsEq.symm⟩,
    ⟨hId₁, hCd₁, hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩,
    ⟨hId₂, hCd₂, hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩⟩

theorem ctMemEqual32_ct_quartz_bridge
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (q0₁ q0₂ : Baochip1xState.interp)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen₁ : xs₁.length = n) (hYLen₁ : ys₁.length = n)
    (hXLen₂ : xs₂.length = n) (hYLen₂ : ys₂.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hRun₁ : Bao1xQuartzChipRun ctMemEqual32Bytes baseAddr ra q0₁ inputs₁ ramTrace₁ envTrace₁
      coreEnv₁ t₁)
    (hRun₂ : Bao1xQuartzChipRun ctMemEqual32Bytes baseAddr ra q0₂ inputs₂ ramTrace₂ envTrace₂
      coreEnv₂ t₂)
    (hPub0 : Bao1xCtChipPubInit (q0₁, ramTrace₁ 0) (q0₂, ramTrace₂ 0) (envTrace₁ 0) (envTrace₂ 0))
    (hPubIn : Bao1xCtChipPubInputsEq q0₁ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hXMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem) xPtr xs₁)
    (hYMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem) yPtr ys₁)
    (hXMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem) xPtr xs₂)
    (hYMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem) yPtr ys₂)
    (hX0₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₁ : (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n)
    (hX0₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨0, by decide⟩ = 0#32)
    (hRa₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨1, by decide⟩ = ra)
    (hSp₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨2, by decide⟩ = sp0)
    (hA0₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨10, by decide⟩ = xPtr)
    (hA1₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨11, by decide⟩ = yPtr)
    (hA2₂ : (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1) ⟨12, by decide⟩ =
      BitVec.ofNat 32 n) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
    let _st₂T := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂
    let regs₁0 := qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1
    let regs₁T := qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1
    let mem₁T :=
      applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem
    let regs₂0 := qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1
    let regs₂T := qvecGet (cpuRegFile qget(_st₂T.vexCore.cpuAclk)).2.2.1
    let mem₂T :=
      applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₂).extMem
    t₁ = t₂ ∧
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
     qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     regs₁T ⟨0, by decide⟩ = 0#32 ∧ regs₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     regs₁T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₁T r = regs₁0 r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_st₂T.vexCore.debugAclk) ∧
     qget(_st₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     regs₂T ⟨0, by decide⟩ = 0#32 ∧ regs₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     regs₂T ⟨2, by decide⟩ = sp0 ∧ (∀ r ∈ calleeSavedRegs, regs₂T r = regs₂0 r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) := by
  have hFit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCode.1
  have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
  have hM2Img : InM2Aperture baseAddr ctMemEqual32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.ctMemEqual32_byteIsConstantTimeAt baseAddr ra
    (fun _ _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
    ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
  obtain ⟨sec₁, hXs₁, hYs₁, hCm₁, hRg₁, hM64₁, hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ _ _
      hSp16 hSpBound hStackM2 hXLen₁ hYLen₁ hXM2 hYM2 hXDisj hYDisj hXMem₁ hYMem₁
      hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, hXs₂, hYs₂, hCm₂, hRg₂, hM64₂, hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₂ ys₂ _ _
      hSp16 hSpBound hStackM2 hXLen₂ hYLen₂ hXM2 hYM2 hXDisj hYDisj hXMem₂ hYMem₂
      hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := baochip1xQuartz_ct_joint_lockstep_specInv
    Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x
    ctMemEqual32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₁ hKRa₁)
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₂ hKRa₂)
    (CtMemPairSpecInv baseAddr)
    (fun _ _ _ _ _ _ hC₁ _ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂ hR₁ hR₂ =>
      ctMemPairSpecInv_init hC₁ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂
        (by have := (hR₁ .sp).symm.trans (hKSp₁.trans (hKSp₂.symm.trans (hR₂ .sp))); exact this))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂
        hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂ hCm₁ hStt₁
        hCm₂ hStt₂ =>
      ctMemPairSpecInv_preserve hM2P hCode.2.1 hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂
        hSp₁ hSp₂ hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂
        hCm₁ hStt₁ hCm₂ hStt₂)
    (fun _ _ _ _ _ hStg hF₁ hSp₁ _ hPair =>
      ctMemEqual32_specEx_of_pairInv hM2P hCode.2.1 hCode.2.2.2 hStg hF₁ hSp₁ hPair)
    q0₁ q0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hPubIn hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, hMmT₁, _, hRgT₂, hMmT₂, _⟩⟩
  rw [hXs₁, hYs₁, hCm₁, hRg₁, hM64₁] at hP₁
  rw [hXs₂, hYs₂, hCm₂, hRg₂, hM64₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩ :=
    ctMemEqual32_ct_extract_post hXLen₁ hYLen₁ hXM2 hYM2 hXMem₁ hYMem₁ hSp₁ hP₁ hRgT₁ hMmT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩ :=
    ctMemEqual32_ct_extract_post hXLen₂ hYLen₂ hXM2 hYM2 hXMem₂ hYMem₂ hSp₂ hP₂ hRgT₂ hMmT₂
  exact ⟨htEq, hObsEq,
    ⟨hId₁, hSy₁, hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩,
    ⟨hId₂, hSy₂, hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩⟩

theorem ctMemEqual32_ct_silicon_bridge
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat)
    (hCode : Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra)
    (hSp16 : sp0.toNat % 16 = 0) (hSpBound : ctMemEqual32StackBound ≤ sp0.toNat)
    (hStackM2 : InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128)
    (hXLen₁ : xs₁.length = n) (hYLen₁ : ys₁.length = n)
    (hXLen₂ : xs₂.length = n) (hYLen₂ : ys₂.length = n)
    (hXM2 : InM2Aperture xPtr (4 * n)) (hYM2 : InM2Aperture yPtr (4 * n))
    (hXDisj : xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat)
    (hYDisj : yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat)
    (hRun₁ : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hRun₂ : Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPub0 : Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0))
    (hPubIn : Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hXMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) xPtr xs₁)
    (hYMem₁ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) yPtr ys₁)
    (hXMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) xPtr xs₂)
    (hYMem₂ : PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) yPtr ys₂)
    (hX0₁ : siliconAbsReg hBij invBit a0₁ ⟨0, by decide⟩ = 0#32)
    (hRa₁ : siliconAbsReg hBij invBit a0₁ ⟨1, by decide⟩ = ra)
    (hSp₁ : siliconAbsReg hBij invBit a0₁ ⟨2, by decide⟩ = sp0)
    (hA0₁ : siliconAbsReg hBij invBit a0₁ ⟨10, by decide⟩ = xPtr)
    (hA1₁ : siliconAbsReg hBij invBit a0₁ ⟨11, by decide⟩ = yPtr)
    (hA2₁ : siliconAbsReg hBij invBit a0₁ ⟨12, by decide⟩ = BitVec.ofNat 32 n)
    (hX0₂ : siliconAbsReg hBij invBit a0₂ ⟨0, by decide⟩ = 0#32)
    (hRa₂ : siliconAbsReg hBij invBit a0₂ ⟨1, by decide⟩ = ra)
    (hSp₂ : siliconAbsReg hBij invBit a0₂ ⟨2, by decide⟩ = sp0)
    (hA0₂ : siliconAbsReg hBij invBit a0₂ ⟨10, by decide⟩ = xPtr)
    (hA1₂ : siliconAbsReg hBij invBit a0₂ ⟨11, by decide⟩ = yPtr)
    (hA2₂ : siliconAbsReg hBij invBit a0₂ ⟨12, by decide⟩ = BitVec.ofNat 32 n) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    let mem₁T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem
    let mem₂T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) := by
  have hFit : baseAddr.toNat + ctMemEqual32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM2424 : InM2Aperture baseAddr 424 := by simpa [ctMemEqual32Bytes_size] using hCode.1
  have hM2P : InM2Aperture baseAddr ctMemEqualPadded.size := by rwa [ctMemEqualPadded_size]
  have hM2Img : InM2Aperture baseAddr ctMemEqual32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.ctMemEqual32_byteIsConstantTimeAt baseAddr ra
    (fun _ _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub CtMemEqual32Pub :=
    ⟨sp0, ⟨xPtr.zeroExtend 64, yPtr.zeroExtend 64, n⟩⟩
  obtain ⟨sec₁, hXs₁, hYs₁, hCm₁, hRg₁, hM64₁, hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ _ _
      hSp16 hSpBound hStackM2 hXLen₁ hYLen₁ hXM2 hYM2 hXDisj hYDisj hXMem₁ hYMem₁
      hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, hXs₂, hYs₂, hCm₂, hRg₂, hM64₂, hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    ctMemEqual32_ct_sec_setup baseAddr ra sp0 xPtr yPtr n xs₂ ys₂ _ _
      hSp16 hSpBound hStackM2 hXLen₂ hYLen₂ hXM2 hYM2 hXDisj hYDisj hXMem₂ hYMem₂
      hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := baochip1xSilicon_ct_joint_lockstep_specInv
    Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x hBij invBit hStep
    ctMemEqual32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hV₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hV₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₁ hKRa₁)
    (ctMemEqual32GuardPolicy baseAddr ra sp0 _ _ hM2424 hCode.2.1 hCode.2.2.1 hCode.2.2.2
      hSp16 hSpBound hStackM2 hKSp₂ hKRa₂)
    (CtMemPairSpecInv baseAddr)
    (fun _ _ _ _ _ _ hC₁ _ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂ hR₁ hR₂ =>
      ctMemPairSpecInv_init hC₁ hF₁ hF₂ hW₁ hM₁ hE₁ hW₂ hM₂ hE₂
        (by have := (hR₁ .sp).symm.trans (hKSp₁.trans (hKSp₂.symm.trans (hR₂ .sp))); exact this))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂ hSp₁ hSp₂
        hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂ hCm₁ hStt₁
        hCm₂ hStt₂ =>
      ctMemPairSpecInv_preserve hM2P hCode.2.1 hStg hStg' hFEq hF₁ hF₁' hF₂ hF₂' hLk₁ hLk₂
        hSp₁ hSp₂ hSp₁' hPair hR₁ hR₂ hev₁ hev₂ hSt₁ hSt₂ hNR₁ hNR₂ hDI₁ hDI₂ hG₁ hG₂ hNe₁ hNe₂
        hCm₁ hStt₁ hCm₂ hStt₂)
    (fun _ _ _ _ _ hStg hF₁ hSp₁ _ hPair =>
      ctMemEqual32_specEx_of_pairInv hM2P hCode.2.1 hCode.2.2.2 hStg hF₁ hSp₁ hPair)
    a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hPubIn hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, hMmT₁, _, hRgT₂, hMmT₂, _⟩⟩
  rw [hXs₁, hYs₁, hCm₁, hRg₁, hM64₁] at hP₁
  rw [hXs₂, hYs₂, hCm₂, hRg₂, hM64₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩ :=
    ctMemEqual32_ct_extract_post hXLen₁ hYLen₁ hXM2 hYM2 hXMem₁ hYMem₁ hSp₁ hP₁ hRgT₁ hMmT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩ :=
    ctMemEqual32_ct_extract_post hXLen₂ hYLen₂ hXM2 hYM2 hXMem₂ hYMem₂ hSp₂ hP₂ hRgT₂ hMmT₂
  exact ⟨htEq, hObsEq,
    ⟨hId₁, hSy₁, hx0₁, ha0₁, hsp₁, hcs₁, hx₁, hy₁⟩,
    ⟨hId₂, hSy₂, hx0₂, ha0₂, hsp₂, hcs₂, hx₂, hy₂⟩⟩

theorem ctMemEqual32_ct_silicon_cert_bridge
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 xPtr yPtr : BitVec 32) (n : Nat)
    (xs₁ ys₁ xs₂ ys₂ : List (BitVec 32))
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    let mem₁T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem
    let mem₂T := applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem
    Bao1xCodeLayout ctMemEqual32Bytes baseAddr ra →
    sp0.toNat % 16 = 0 → ctMemEqual32StackBound ≤ sp0.toNat →
    InM2Aperture (sp0 - BitVec.ofNat 32 ctMemEqual32StackBound) 128 →
    xs₁.length = n → ys₁.length = n → xs₂.length = n → ys₂.length = n →
    InM2Aperture xPtr (4 * n) → InM2Aperture yPtr (4 * n) →
    (xPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ xPtr.toNat) →
    (yPtr.toNat + 4 * n ≤ sp0.toNat - ctMemEqual32StackBound ∨ sp0.toNat ≤ yPtr.toNat) →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      ctMemEqual32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ →
    Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0) →
    Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂) →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) xPtr xs₁ →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem) yPtr ys₁ →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) xPtr xs₂ →
    PhysMemHasWords32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem) yPtr ys₂ →
    siliconAbsReg hBij invBit a0₁ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₁ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₁ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₁ ⟨10, by decide⟩ = xPtr →
    siliconAbsReg hBij invBit a0₁ ⟨11, by decide⟩ = yPtr →
    siliconAbsReg hBij invBit a0₁ ⟨12, by decide⟩ = BitVec.ofNat 32 n →
    siliconAbsReg hBij invBit a0₂ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₂ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₂ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₂ ⟨10, by decide⟩ = xPtr →
    siliconAbsReg hBij invBit a0₂ ⟨11, by decide⟩ = yPtr →
    siliconAbsReg hBij invBit a0₂ ⟨12, by decide⟩ = BitVec.ofNat 32 n →
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r) ∧
     PhysMemHasWords32 mem₁T xPtr xs₁ ∧ PhysMemHasWords32 mem₁T yPtr ys₁) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r) ∧
     PhysMemHasWords32 mem₂T xPtr xs₂ ∧ PhysMemHasWords32 mem₂T yPtr ys₂) :=
  ctMemEqual32_ct_silicon_bridge (Classical.choice hCert.bijection.2.2) invBit
    (siliconStepEquiv_of_cert hCert) baseAddr ra sp0 xPtr yPtr n xs₁ ys₁ xs₂ ys₂
    a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂

theorem addMul32_ct_silicon_cert_bridge
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (baseAddr ra sp0 a₁ b₁ c₁ a₂ b₂ c₂ : BitVec 32)
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState) (t₁ t₂ : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    Bao1xCodeLayout addMul32Bytes baseAddr ra →
    Bao1xStackLayout sp0 addMul32StackBound →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ →
    Bao1xSiliconNetlistRun (siliconStep := siliconStep) hBij invBit
      addMul32Bytes baseAddr ra a0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ →
    Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0) →
    Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂) →
    siliconAbsReg hBij invBit a0₁ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₁ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₁ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₁ ⟨10, by decide⟩ = a₁ →
    siliconAbsReg hBij invBit a0₁ ⟨11, by decide⟩ = b₁ →
    siliconAbsReg hBij invBit a0₁ ⟨12, by decide⟩ = c₁ →
    siliconAbsReg hBij invBit a0₂ ⟨0, by decide⟩ = 0#32 →
    siliconAbsReg hBij invBit a0₂ ⟨1, by decide⟩ = ra →
    siliconAbsReg hBij invBit a0₂ ⟨2, by decide⟩ = sp0 →
    siliconAbsReg hBij invBit a0₂ ⟨10, by decide⟩ = a₂ →
    siliconAbsReg hBij invBit a0₂ ⟨11, by decide⟩ = b₂ →
    siliconAbsReg hBij invBit a0₂ ⟨12, by decide⟩ = c₂ →
    t₁ = t₂ ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
     qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₁T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₁T ⟨10, by decide⟩ = a₁ * b₁ + c₁ ∧
     siliconAbsReg hBij invBit a₁T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₁T r = siliconAbsReg hBij invBit a0₁ r)) ∧
    (DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
     qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
     siliconAbsReg hBij invBit a₂T ⟨0, by decide⟩ = 0#32 ∧
     siliconAbsReg hBij invBit a₂T ⟨10, by decide⟩ = a₂ * b₂ + c₂ ∧
     siliconAbsReg hBij invBit a₂T ⟨2, by decide⟩ = sp0 ∧
     (∀ r ∈ calleeSavedRegs,
       siliconAbsReg hBij invBit a₂T r = siliconAbsReg hBij invBit a0₂ r)) := by
  extract_lets hBij eff₁ eff₂ a₁T a₂T _q₁T _q₂T
  intro hCode hStack hRun₁ hRun₂ hPub0 hPubIn
    hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁ hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hFit : baseAddr.toNat + addMul32Bytes.size < 2 ^ 32 := by
    have := hCode.1.no_wrap; omega
  have hM284 : InM2Aperture baseAddr 84 := by simpa [addMul32Bytes_size] using hCode.1
  have hM2Img : InM2Aperture baseAddr addMul32Bytes.size :=
    ⟨hCode.1.1, by have := hCode.1.2; omega⟩
  have hCt := LeanQbe.T.Rv32.addMul32_byteIsConstantTimeAt baseAddr ra
    (fun _ => Std.ExtHashMap.emp) hCode.2.1 hFit hCode.2.2.1 hCode.2.2.2
  let pub : LeanQbe.T.Rv32.Rv32SmoothPub Unit := ⟨sp0, ()⟩
  obtain ⟨sec₁, ha₁, hb₁, hc₁, hCm₁, hRg₁, hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁,
    hDm₁, hInt₁, hRAg₁, hMAg₁, hDom₁⟩ :=
    addMul32_ct_sec_setup baseAddr ra sp0 a₁ b₁ c₁ _ _
      hStack.1 hStack.2.1 hStack.2.2 hX0₁ hRa₁ hSp₁ hA0₁ hA1₁ hA2₁
  obtain ⟨sec₂, ha₂, hb₂, hc₂, hCm₂, hRg₂, hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂,
    hDm₂, hInt₂, hRAg₂, hMAg₂, hDom₂⟩ :=
    addMul32_ct_sec_setup baseAddr ra sp0 a₂ b₂ c₂ _ _
      hStack.1 hStack.2.1 hStack.2.2 hX0₂ hRa₂ hSp₂ hA0₂ hA1₂ hA2₂
  have hLock := baochip1xSilicon_ct_joint_lockstep_specInv
    Kraken.RISCV.CT.CtProfile.zkt_refines_bao1x hBij invBit (siliconStepEquiv_of_cert hCert)
    addMul32Bytes baseAddr (fun _ => baseAddr) (fun _ => ra) _ _ _ hCt
    pub sec₁ sec₂ ⟨hEmb₁, hArgs₁, hKRa₁, hKSp₁, hS16₁, hSB₁, hDm₁, hInt₁⟩
    ⟨hEmb₂, hArgs₂, hKRa₂, hKSp₂, hS16₂, hSB₂, hDm₂, hInt₂⟩
    (addMul32CtGuardPolicy baseAddr ra _ _ hM284 hCode.2.1 hCode.2.2.2)
    (addMul32CtGuardPolicy baseAddr ra _ _ hM284 hCode.2.1 hCode.2.2.2)
    (fun _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ => trivial)
    (fun _ _ _ _ _ _ hF₁ hSp₁ hExt₁ _ =>
      specExLeakAgree_of_ctSafe
        (addMul32_specExCtSafe_of_extraInv hF₁ hSp₁ hExt₁ hM284 hCode.2.1 hCode.2.2.2))
    a0₁ a0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ t₁ t₂
    hRun₁.1 hRun₂.1 hRun₁.2.1 hRun₂.2.1 hRun₁.2.2.1 hRun₂.2.2.1 hPub0 hM2Img hCode.2.2.2
    hRun₁.2.2.2.1 hRun₂.2.2.2.1 hRun₁.2.2.2.2.1 hRun₂.2.2.2.2.1
    hRun₁.2.2.2.2.2.1 hRun₂.2.2.2.2.2.1 hPubIn hRun₁.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.1
    hRAg₁ hMAg₁ rfl hDom₁ hRAg₂ hMAg₂ rfl hDom₂
    hRun₁.2.2.2.2.2.2.2.1 hRun₁.2.2.2.2.2.2.2.2 hRun₂.2.2.2.2.2.2.2.1 hRun₂.2.2.2.2.2.2.2.2
  rcases hLock with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hObsEq,
    ⟨ks₁_f, ks₂_f, hP₁, hP₂, hRgT₁, _, _, hRgT₂, _, _⟩⟩
  rw [ha₁, hb₁, hc₁, hRg₁] at hP₁
  rw [ha₂, hb₂, hc₂, hRg₂] at hP₂
  obtain ⟨hx0₁, ha0₁, hsp₁, hcs₁⟩ := addMul32_ct_extract_post hSp₁ ⟨hP₁.1, hP₁.2.1⟩ hRgT₁
  obtain ⟨hx0₂, ha0₂, hsp₂, hcs₂⟩ := addMul32_ct_extract_post hSp₂ ⟨hP₂.1, hP₂.2.1⟩ hRgT₂
  exact ⟨htEq, hObsEq,
    ⟨hId₁, hSy₁, hx0₁, ha0₁, hsp₁, hcs₁⟩,
    ⟨hId₂, hSy₂, hx0₂, ha0₂, hsp₂, hcs₂⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd
