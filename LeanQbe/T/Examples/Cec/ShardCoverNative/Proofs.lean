/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ShardCoverNative.Program
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Separation-Logic WP & `ModuleOk` Proofs for Native `ShardCover` (`Cec.ShardCoverNative.Proofs`)

Proves `ModuleOk shardCoverEnv shardCoverMod` and packages `shardCoverUnit : QbeUnit` (`<= std3`):
- `shardLiftLit_wp`: `O(1)` literal lifting equals `(liftLitRaw nPi witBs lit).toBitVec`.
- `shardCheckGates_wp`: `rc = 1#64` certifies topological WF + lifted gate agreement for all
  `0 ≤ i < nSubG`.
- `shardCheckOuts_wp`: `rc = 1#64` certifies boundedness + lifted output agreement for all
  `0 ≤ k < nSubO`.
- `checkTrimWitness_wp`: `rc = 1#64` certifies `TrimWitnessOk origBs subBs witBs`.
- `checkMaskCover_wp`: `rc = 1#64` certifies `MaskCoverOk bufBs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ShardCoverNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref

public section

/-! ## 1. Unaligned `u32` Load & `u8` Load/Store Helpers over `Eq (bs.At base)` -/

private theorem bv32_ofUInt8_eq (b : UInt8) :
    b.toUInt32.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat]
  have hb := b.toNat_lt; omega

private theorem rdU32At_toBitVec_eq {bs : List UInt8} {off : Nat} (hoff : off + 4 ≤ bs.length) :
    (rdU32At bs off).toBitVec =
      BitVec.ofNat 32 (bs[off]'(by omega)).toNat |||
      (BitVec.ofNat 32 (bs[off + 1]'(by omega)).toNat <<< 8) |||
      (BitVec.ofNat 32 (bs[off + 2]'(by omega)).toNat <<< 16) |||
      (BitVec.ofNat 32 (bs[off + 3]'(by omega)).toNat <<< 24) := by
  unfold rdU32At
  simp only [hoff, ↓reduceDIte, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, bv32_ofUInt8_eq]
  have hs8 (x : BitVec 32) : x <<< (UInt32.toBitVec 8 % 32) = x <<< 8 := rfl
  have hs16 (x : BitVec 32) : x <<< (UInt32.toBitVec 16 % 32) = x <<< 16 := rfl
  have hs24 (x : BitVec 32) : x <<< (UInt32.toBitVec 24 % 32) = x <<< 24 := rfl
  rw [hs8, hs16, hs24]

private theorem loadVal_u32_At {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 off) = some (rdU32At bs off).toBitVec := by
  rw [rdU32At_toBitVec_eq hoff]
  exact loadVal_bytes_u32 hoff hlen hm

private theorem loadVal_u32_At_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 base = some (rdU32At bs 0).toBitVec := by
  simpa using loadVal_u32_At (off := 0) hoff hlen hm

private theorem bv64_add_ofNat (a : BitVec 64) {x y : Nat} (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
    Nat.mod_eq_of_lt hxy]

private theorem bv64_shl_nat {n s : Nat} (hn : n * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< s) = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : n < 2 ^ 64 := by
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have : n ≤ n * 2 ^ s := Nat.le_mul_of_pos_right n (by omega)
    omega
  rw [Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]

private theorem extuw_toBitVec (w : UInt32) :
    BitVec.setWidth 64 w.toBitVec = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]

private theorem bv32_ushr1_eq (w : UInt32) :
    (w.toBitVec >>> 1) = (w >>> 1).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    UInt32.toNat_shiftRight]
  rfl

private theorem bv64_ofNat_add {x y : Nat} (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
    Nat.mod_eq_of_lt hxy]

private theorem bv64_add_lit (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + OfNat.ofNat y = a + BitVec.ofNat 64 (x + y) :=
  bv64_add_ofNat a hxy

private theorem bv64_lit_add (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + OfNat.ofNat x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
  bv64_add_ofNat a hxy

private theorem bv64_ofNat_add_lit (x y : Nat) (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + OfNat.ofNat y = BitVec.ofNat 64 (x + y) :=
  bv64_ofNat_add hxy

private theorem bv64_lit_add_ofNat (x y : Nat) (hxy : x + y < 2 ^ 64) :
    OfNat.ofNat x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) :=
  bv64_ofNat_add hxy

private theorem bv64_ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ult_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (OfNat.ofNat y) = decide (x < y) :=
  bv64_ult_ofNat hx hy

private theorem bv64_ule_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ule_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (OfNat.ofNat y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

private theorem bv64_lit_ule {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (OfNat.ofNat x : BitVec 64).ule (BitVec.ofNat 64 y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

private theorem int_toBytes_nat_1 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = Int.toBytes 1 (v.toNat : Int) := by
  have heq : v.toInt % (2 : Int) ^ 8 = (v.toNat : Int) % (2 : Int) ^ 8 := by
    rw [BitVec.toInt_eq_msb_cond]; cases v.msb
    · rfl
    · simp only [↓reduceIte]
      rw [show (2 : Int) ^ 8 = ((2 ^ 8 : Nat) : Int) by decide, Int.sub_emod_right]
  rw [← Int.toBytes_emod 1 v.toInt, ← Int.toBytes_emod 1 (v.toNat : Int)]
  change Int.toBytes 1 (v.toInt % (2 : Int) ^ 8) = Int.toBytes 1 ((v.toNat : Int) % (2 : Int) ^ 8)
  rw [heq]

private theorem store_u8_At {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
    (Eq ((bs.set i (UInt8.ofBitVec v)).At base) ⋆ R)
      (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hsplit : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hsplitSet : bs.set i (UInt8.ofBitVec v) =
      bs.take i ++ ([UInt8.ofBitVec v] ++ bs.drop (i + 1)) := by
    conv => lhs; rw [hsplit]
    rw [List.set_append_right _ _ (by simp [List.length_take_of_le (Nat.le_of_lt hi)]),
      List.length_take_of_le (Nat.le_of_lt hi), Nat.sub_self]; rfl
  have hcellEq : ∀ b : UInt8, Eq ([b].At (base + BitVec.ofNat 64 i)) =
      cell (t := i8) (base + BitVec.ofNat 64 i) b.toBitVec := fun b => by
    dsimp only [cell, toBits, Ty.bytes, Ty.size]
    rw [show BitVec.setWidth 8 b.toBitVec = b.toBitVec from rfl,
      int_toBytes_nat_1 b.toBitVec, show b.toBitVec.toNat = b.toNat from rfl, toBytes_u8]
  have hmCell : (cell (t := i8) (base + BitVec.ofNat 64 i) bs[i].toBitVec ⋆
      (Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)) ⋆ R)) m := by
    conv at hm => arg 1; arg 1; rw [hsplit]
    rw [eq_append_At base (bs.take i) _ (by simp [List.length_take_of_le (Nat.le_of_lt hi)]; omega),
      List.length_take_of_le (Nat.le_of_lt hi),
      eq_append_At (base + BitVec.ofNat 64 i) [bs[i]] _ (by simp; omega), hcellEq bs[i]] at hm
    exact sep_ac hm
  obtain ⟨hok, hm'⟩ := store_cell (t := i8) v (by decide) hmCell; refine ⟨hok, ?_⟩
  have hvEq : (UInt8.ofBitVec v).toBitVec = v := rfl
  rw [← hvEq, ← hcellEq (UInt8.ofBitVec v)] at hm'
  have htkL : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hmRe : ((Eq ((bs.take i).At base) ⋆
      (Eq ([UInt8.ofBitVec v].At (base + BitVec.ofNat 64 (bs.take i).length)) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 (bs.take i).length +
          BitVec.ofNat 64 [UInt8.ofBitVec v].length)))) ⋆ R)
      (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by rw [htkL]; exact sep_ac hm'
  rwa [← eq_append_At (base + BitVec.ofNat 64 (bs.take i).length) [UInt8.ofBitVec v] _
        (by simp; omega),
      ← eq_append_At base (bs.take i) _ (by simp [htkL]; omega), ← hsplitSet] at hmRe

private theorem stepCall {Γ : Env} {as bs rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X) (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩

/-! ## 2. `shard_lift_lit` Specification & WP Proof -/

@[expose] def shardLiftLitSpec : Spec [i64, i64, i32] [i32] :=
  fun (nPi, wit, lit, ()) m Q _ =>
    ∃ (witBs : List UInt8) (R : Mem 64 → Prop),
      nPi.toNat < cecMaxNodes ∧
      witBs.length ≤ 2 ^ 64 ∧
      (nPi.toNat < (UInt32.ofBitVec lit >>> 1).toNat →
        4 * ((UInt32.ofBitVec lit >>> 1).toNat - (nPi.toNat + 1)) + 4 ≤ witBs.length) ∧
      (Eq (witBs.At wit) ⋆ R) m ∧
      Q ((liftLitRaw nPi.toNat witBs (UInt32.ofBitVec lit)).toBitVec, ()) m

public theorem shardLiftLit_wp (Γ : Env) :
    ∀ xs m Q X, shardLiftLitSpec xs m Q X → Func.wp Γ shardLiftLitBody xs m Q X := by
  rintro ⟨nPi, wit, lit, ⟨⟩⟩ m Q X ⟨witBs, R, hnPi, hwLen, hwFit, hm, hQ⟩
  let l : UInt32 := UInt32.ofBitVec lit
  have hlEq : l.toBitVec = lit := rfl
  dsimp only [Func.wp, shardLiftLitBody]; t_wp_unfold
  rw [← hlEq, bv32_ushr1_eq l, extuw_toBitVec (l >>> 1)]
  have hvLt : (l >>> 1).toNat < 2 ^ 32 := (l >>> 1).toNat_lt
  have hule : (BitVec.ofNat 64 (l >>> 1).toNat).ule nPi = decide ((l >>> 1).toNat ≤ nPi.toNat) := by
    rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (l >>> 1).toNat < 2 ^ 64)]
  rw [hule]
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · have hle' : (l >>> 1).toNat ≤ nPi.toNat := of_decide_eq_true hle
    have hlEqLift : l.toBitVec = (liftLitRaw nPi.toNat witBs l).toBitVec := by
      unfold liftLitRaw liftNodeRaw
      simp only [hle', ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, UInt32.toNat_or]
      have h2lt : 2 * (l >>> 1).toNat < 2 ^ 32 := by
        rw [UInt32.toNat_shiftRight]; have := l.toNat_lt; simp; omega
      have hof : (UInt32.ofNat (2 * (l >>> 1).toNat)).toNat = 2 * (l >>> 1).toNat := by
        change (2 * (l >>> 1).toNat) % 2 ^ 32 = _; exact Nat.mod_eq_of_lt h2lt
      rw [hof, UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
      have hl1 : l.toNat % 2 < 2 ^ 1 := by simpa using Nat.mod_lt l.toNat (by decide : 0 < 2)
      have hsh : 2 * (l >>> 1).toNat = (l >>> 1).toNat <<< 1 := by rw [Nat.shiftLeft_eq]; omega
      rw [hsh, ← Nat.shiftLeft_add_eq_or_of_lt hl1, Nat.shiftLeft_eq, UInt32.toNat_shiftRight]
      simp; omega
    rw [hlEqLift]; exact hQ
  · have hgt' : nPi.toNat < (l >>> 1).toNat := by have := of_decide_eq_false hgt; omega
    have hbase : nPi + 1 = BitVec.ofNat 64 (nPi.toNat + 1) := by
      apply BitVec.eq_of_toNat_eq
      unfold cecMaxNodes at hnPi
      simp [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nPi.toNat + 1 < 2 ^ 64)]
    let idx := (l >>> 1).toNat - (nPi.toNat + 1)
    have hsub : BitVec.ofNat 64 (l >>> 1).toNat - BitVec.ofNat 64 (nPi.toNat + 1) =
        BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq
      unfold cecMaxNodes at hnPi
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (l >>> 1).toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nPi.toNat + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
      dsimp [idx]; omega
    have hoff : (BitVec.ofNat 64 idx <<< 2) = BitVec.ofNat 64 (4 * idx) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := idx) (s := 2) (by dsimp [idx]; omega)
    rw [hbase, hsub, hoff]
    refine ⟨(rdU32At witBs (4 * idx)).toBitVec,
      loadVal_u32_At (off := 4 * idx) (hwFit hgt') hwLen hm, ?_⟩
    rw [extuw_toBitVec]
    let oi := (rdU32At witBs (4 * idx)).toNat
    have hoiLt : oi < 2 ^ 32 := (rdU32At witBs (4 * idx)).toNat_lt
    unfold cecMaxNodes at hnPi
    rw [bv64_ofNat_add (by omega : nPi.toNat + 1 + oi < 2 ^ 64)]
    have hnd2 : (BitVec.ofNat 64 (nPi.toNat + 1 + oi) <<< 1) =
        BitVec.ofNat 64 (2 * (nPi.toNat + 1 + oi)) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nPi.toNat + 1 + oi) (s := 1) (by omega)
    rw [hnd2]
    have hres : (BitVec.setWidth 32 (BitVec.ofNat 64 (2 * (nPi.toNat + 1 + oi))) |||
        (l.toBitVec &&& 1)) = (liftLitRaw nPi.toNat witBs l).toBitVec := by
      unfold liftLitRaw liftNodeRaw
      have hnotLe : ¬ (l >>> 1).toNat ≤ nPi.toNat := by omega
      simp only [hnotLe, ↓reduceIte, UInt32.toBitVec_or, UInt32.toBitVec_and]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
      change (2 * (nPi.toNat + 1 + oi)) % 2 ^ 64 % 2 ^ 32 = (2 * (nPi.toNat + 1 + oi)) % 2 ^ 32
      have hlt64 : 2 * (nPi.toNat + 1 + oi) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]
    rw [hres]; exact hQ

/-! ## 3. `shard_check_gates` Specification & WP Proof -/

@[expose] def shardCheckGatesSpec : Spec [i64, i64, i64] [i64] :=
  fun (orig, sub, wit, ()) m Q _ =>
    ∃ (origBs subBs witBs : List UInt8) (nPi nOrigG nOrigO nSubG nSubO : Nat) (R : Mem 64 → Prop),
      (rdU32At origBs 8).toNat = nPi ∧
      (rdU32At origBs 12).toNat = nOrigG ∧
      (rdU32At origBs 16).toNat = nOrigO ∧
      (rdU32At subBs 12).toNat = nSubG ∧
      (rdU32At subBs 16).toNat = nSubO ∧
      nPi + 1 + nOrigG < cecMaxNodes ∧
      nPi + 1 + nSubG < cecMaxNodes ∧
      origBs.length = 20 + 8 * nOrigG + 8 * nOrigO ∧
      subBs.length = 20 + 8 * nSubG + 8 * nSubO ∧
      witBs.length = 4 * nSubG + 4 * nSubO ∧
      origBs.length ≤ 2 ^ 64 ∧ subBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ i < nSubG,
          let oi := (rdU32At witBs (4 * i)).toNat
          let sl := rdU32At subBs (20 + 8 * i)
          let sr := rdU32At subBs (20 + 8 * i + 4)
          oi < nOrigG ∧
          (sl >>> 1).toNat < nPi + 1 + i ∧ (sr >>> 1).toNat < nPi + 1 + i ∧
          liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) ∧
          liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4)) →
        Q (r, ()) m)

public theorem shardCheckGates_wp (Γ : Env)
    (hLift : ∀ xs m Q X, shardLiftLitSpec xs m Q X →
      Γ "shard_lift_lit" [i64, i64, i32] [i32] xs m Q X) :
    ∀ xs m Q X, shardCheckGatesSpec xs m Q X → Func.wp Γ shardCheckGatesBody xs m Q X := by
  rintro ⟨orig, sub, wit, ⟨⟩⟩ m Q X
    ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      hPi, hOG, hOO, hSG, hSO, hONodes, hSNodes, hOLen, hSLen, hWLen,
      hOFit, hSFit, hWFit, hm, hQ⟩
  have hmOrig : (Eq (origBs.At orig) ⋆ (Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmSub : (Eq (subBs.At sub) ⋆ (Eq (origBs.At orig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ R)) m := sep_ac hm
  dsimp only [Func.wp, shardCheckGatesBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hSFit hmSub, ?_⟩
  simp only [extuw_toBitVec, hPi, hOG, hSG]
  have hSNodes64 : nPi + 1 + nSubG < 2 ^ 64 := by unfold cecMaxNodes at hSNodes; omega
  have hONodes64 : nPi + 1 + nOrigG < 2 ^ 64 := by unfold cecMaxNodes at hONodes; omega
  by_cases hZero : nSubG = 0
  · subst hZero
    refine ⟨fun _ => hQ 1#64 (Or.inr rfl) (fun _ i hi => absurd hi (Nat.not_lt_zero i)),
      fun hne => absurd rfl hne⟩
  · have hSGpos : 0 < nSubG := Nat.pos_of_ne_zero hZero
    have hSGne : BitVec.ofNat 64 nSubG ≠ 0 := fun h =>
      hZero (by have := congrArg BitVec.toNat h
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nSubG < 2 ^ 64)] at this
                exact this)
    refine ⟨fun heq => absurd heq hSGne, fun _ => ?_⟩
    have hbase : BitVec.ofNat 64 nPi + 1 = BitVec.ofNat 64 (nPi + 1) :=
      bv64_ofNat_add_lit nPi 1 (by omega)
    rw [hbase]
    let invProp (k : Nat) : Prop :=
      ∀ i < k,
        let oi := (rdU32At witBs (4 * i)).toNat
        let sl := rdU32At subBs (20 + 8 * i)
        let sr := rdU32At subBs (20 + 8 * i + 4)
        oi < nOrigG ∧
        (sl >>> 1).toNat < nPi + 1 + i ∧ (sr >>> 1).toNat < nPi + 1 + i ∧
        liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) ∧
        liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4)
    refine wp_loop_break_group
      (fun () mEnd => mEnd = m ∧ invProp nSubG)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < nSubG ∧ rem = nSubG - i ∧
        iv = BitVec.ofNat 64 i ∧ mL = m ∧ invProp i)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        subst hmEnd; dsimp only [Blocks.get_here]; t_wp_unfold
        exact hQ 1#64 (Or.inr rfl) (fun _ => hAll))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nSubG (0, ()) m ⟨0, hSGpos, by omega, rfl, rfl,
          fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    have h4i : (BitVec.ofNat 64 i <<< 2) = BitVec.ofNat 64 (4 * i) := by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := i) (s := 2) (by omega)
    rw [h4i]
    refine ⟨_, loadVal_u32_At (off := 4 * i) (by omega) hWFit hmWit, ?_⟩
    rw [extuw_toBitVec]
    let oi := (rdU32At witBs (4 * i)).toNat
    have hoiLt64 : oi < 2 ^ 64 := by have := (rdU32At witBs (4 * i)).toNat_lt; omega
    rw [bv64_ult_ofNat hoiLt64 (by omega : nOrigG < 2 ^ 64)]
    refine ⟨fun hoiOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have hoiLt : oi < nOrigG := of_decide_eq_true hoiOk
    have h8i : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 i).toNat) = BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    have hsubOff0 : sub + 20 + BitVec.ofNat 64 (8 * i) = sub + BitVec.ofNat 64 (20 + 8 * i) :=
      bv64_lit_add sub 20 (8 * i) (by omega)
    have hsubOff1 : sub + BitVec.ofNat 64 (20 + 8 * i) + 4 =
        sub + BitVec.ofNat 64 (20 + 8 * i + 4) := bv64_add_lit sub (20 + 8 * i) 4 (by omega)
    rw [h8i, hsubOff0]
    refine ⟨_, loadVal_u32_At (off := 20 + 8 * i) (by omega) hSFit hmSub, ?_⟩
    rw [hsubOff1]
    refine ⟨_, loadVal_u32_At (off := 20 + 8 * i + 4) (by omega) hSFit hmSub, ?_⟩
    let sl := rdU32At subBs (20 + 8 * i)
    let sr := rdU32At subBs (20 + 8 * i + 4)
    rw [bv64_ofNat_add (by omega : nPi + 1 + i < 2 ^ 64),
        bv32_ushr1_eq sl, extuw_toBitVec, bv32_ushr1_eq sr, extuw_toBitVec]
    have hslLt64 : (sl >>> 1).toNat < 2 ^ 64 := by have := (sl >>> 1).toNat_lt; omega
    have hsrLt64 : (sr >>> 1).toNat < 2 ^ 64 := by have := (sr >>> 1).toNat_lt; omega
    rw [bv64_ult_ofNat hslLt64 (by omega : nPi + 1 + i < 2 ^ 64)]
    refine ⟨fun hlOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have hlLt : (sl >>> 1).toNat < nPi + 1 + i := of_decide_eq_true hlOk
    rw [bv64_ult_ofNat hsrLt64 (by omega : nPi + 1 + i < 2 ^ 64)]
    refine ⟨fun hrOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have hrLt : (sr >>> 1).toNat < nPi + 1 + i := of_decide_eq_true hrOk
    have hnPiBv : (BitVec.ofNat 64 nPi).toNat = nPi := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine stepCall (fun (lsl, ()) m1 => mL = m1 ∧ lsl = (liftLitRaw nPi witBs sl).toBitVec)
      (hLift (BitVec.ofNat 64 nPi, wit, sl.toBitVec, ()) mL _ X
        ⟨witBs, Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ R,
          by rw [hnPiBv]; unfold cecMaxNodes at hONodes ⊢; omega, hWFit,
          fun hgt => by
            change 4 * ((sl >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
            rw [hnPiBv]; omega,
          hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lsl, ⟨⟩⟩ m1 ⟨hm1, hlsl⟩ => ?_
    rcases hm1 with rfl; rcases hlsl with rfl
    refine stepCall (fun (lsr, ()) m2 => mL = m2 ∧ lsr = (liftLitRaw nPi witBs sr).toBitVec)
      (hLift (BitVec.ofNat 64 nPi, wit, sr.toBitVec, ()) mL _ X
        ⟨witBs, Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ R,
          by rw [hnPiBv]; unfold cecMaxNodes at hONodes ⊢; omega, hWFit,
          fun hgt => by
            change 4 * ((sr >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
            rw [hnPiBv]; omega,
          hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lsr, ⟨⟩⟩ m2 ⟨hm2, hlsr⟩ => ?_
    rcases hm2 with rfl; rcases hlsr with rfl
    t_wp_unfold
    have h8oi : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 oi).toNat) = BitVec.ofNat 64 (8 * oi) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoiLt64]
    have horigOff0 : orig + 20 + BitVec.ofNat 64 (8 * oi) =
        orig + BitVec.ofNat 64 (20 + 8 * oi) := bv64_lit_add orig 20 (8 * oi) (by omega)
    have horigOff1 : orig + BitVec.ofNat 64 (20 + 8 * oi) + 4 =
        orig + BitVec.ofNat 64 (20 + 8 * oi + 4) := bv64_add_lit orig (20 + 8 * oi) 4 (by omega)
    rw [h8oi, horigOff0]
    refine ⟨_, loadVal_u32_At (off := 20 + 8 * oi) (by omega) hOFit hmOrig, ?_⟩
    rw [horigOff1]
    refine ⟨_, loadVal_u32_At (off := 20 + 8 * oi + 4) (by omega) hOFit hmOrig, ?_⟩
    refine ⟨fun heqL => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    refine ⟨fun heqR => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
    have heqL' : liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) :=
      UInt32.toBitVec_inj.mp heqL
    have heqR' : liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4) :=
      UInt32.toBitVec_inj.mp heqR
    have hInvNext : invProp (i + 1) := fun j hj => by
      by_cases hji : j = i
      · subst hji; exact ⟨hoiLt, hlLt, hrLt, heqL', heqR'⟩
      · exact hInv j (by omega)
    rw [bv64_ofNat_add_lit i 1 (by omega : i + 1 < 2 ^ 64),
        bv64_ult_ofNat (by omega : i + 1 < 2 ^ 64) (by omega : nSubG < 2 ^ 64)]
    refine ⟨fun hlt => hL (nSubG - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, rfl, hInvNext⟩,
      fun hge => ?_⟩
    have heq : i + 1 = nSubG := by have := of_decide_eq_false hge; omega
    exact hB () _ ⟨rfl, heq ▸ hInvNext⟩

/-! ## 4. `shard_check_outs` Specification & WP Proof -/

@[expose] def shardCheckOutsSpec : Spec [i64, i64, i64] [i64] :=
  fun (orig, sub, wit, ()) m Q _ =>
    ∃ (origBs subBs witBs : List UInt8) (nPi nOrigG nOrigO nSubG nSubO : Nat) (R : Mem 64 → Prop),
      (rdU32At origBs 8).toNat = nPi ∧
      (rdU32At origBs 12).toNat = nOrigG ∧
      (rdU32At origBs 16).toNat = nOrigO ∧
      (rdU32At subBs 12).toNat = nSubG ∧
      (rdU32At subBs 16).toNat = nSubO ∧
      nPi + 1 + nOrigG < cecMaxNodes ∧
      nPi + 1 + nSubG < cecMaxNodes ∧
      1 ≤ nSubO ∧ nSubO ≤ cecMaxOut ∧ nOrigO ≤ cecMaxOut ∧
      origBs.length = 20 + 8 * nOrigG + 8 * nOrigO ∧
      subBs.length = 20 + 8 * nSubG + 8 * nSubO ∧
      witBs.length = 4 * nSubG + 4 * nSubO ∧
      origBs.length ≤ 2 ^ 64 ∧ subBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ k < nSubO,
          let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
          let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
          let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
          ok < nOrigO ∧
          (ql >>> 1).toNat < nPi + 1 + nSubG ∧ (qr >>> 1).toNat < nPi + 1 + nSubG ∧
          liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) ∧
          liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4)) →
        Q (r, ()) m)

public theorem shardCheckOuts_wp (Γ : Env)
    (hLift : ∀ xs m Q X, shardLiftLitSpec xs m Q X →
      Γ "shard_lift_lit" [i64, i64, i32] [i32] xs m Q X) :
    ∀ xs m Q X, shardCheckOutsSpec xs m Q X → Func.wp Γ shardCheckOutsBody xs m Q X := by
  rintro ⟨orig, sub, wit, ⟨⟩⟩ m Q X
    ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      hPi, hOG, hOO, hSG, hSO, hONodes, hSNodes, hSONe, hSOLe, hOOLe,
      hOLen, hSLen, hWLen, hOFit, hSFit, hWFit, hm, hQ⟩
  have hONodes64 : nPi + 1 + nOrigG < 2 ^ 64 := by unfold cecMaxNodes at hONodes; omega
  have hSNodes64 : nPi + 1 + nSubG < 2 ^ 64 := by unfold cecMaxNodes at hSNodes; omega
  have hmOrig : (Eq (origBs.At orig) ⋆ (Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmSub : (Eq (subBs.At sub) ⋆ (Eq (origBs.At orig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ R)) m := sep_ac hm
  dsimp only [Func.wp, shardCheckOutsBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hSFit hmSub, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hSFit hmSub, ?_⟩
  simp only [extuw_toBitVec, hPi, hOG, hOO, hSG, hSO]
  have hogB : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nOrigG).toNat) =
      BitVec.ofNat 64 (8 * nOrigG) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nOrigG < 2 ^ 64)]
  have hsgB : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 nSubG).toNat) =
      BitVec.ofNat 64 (8 * nSubG) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nSubG < 2 ^ 64)]
  have hwgB : (BitVec.ofNat 64 nSubG <<< 2) = BitVec.ofNat 64 (4 * nSubG) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nSubG) (s := 2) (by omega)
  simp only [hogB, bv64_lit_add_ofNat 20 (8 * nOrigG) (by omega),
      hsgB, bv64_lit_add_ofNat 20 (8 * nSubG) (by omega),
      hwgB, bv64_ofNat_add_lit nPi 1 (by omega),
      bv64_ofNat_add hSNodes64]
  let invProp (mK : Nat) : Prop :=
    ∀ k < mK,
      let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
      let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
      let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
      ok < nOrigO ∧
      (ql >>> 1).toNat < nPi + 1 + nSubG ∧ (qr >>> 1).toNat < nPi + 1 + nSubG ∧
      liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) ∧
      liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4)
  refine wp_loop_break_group
    (fun () mEnd => mEnd = m ∧ invProp nSubO)
    (fun rem (kv, ()) mL => ∃ k : Nat, k < nSubO ∧ rem = nSubO - k ∧
      kv = BitVec.ofNat 64 k ∧ mL = m ∧ invProp k)
    (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
      subst hmEnd; dsimp only [Blocks.get_here]; t_wp_unfold
      exact hQ 1#64 (Or.inr rfl) (fun _ => hAll))
    ?_
    (fun _ L _ hL => by
      t_wp_unfold
      exact hL nSubO (0, ()) m ⟨0, hSONe, by omega, rfl, rfl,
        fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
  rintro B L rem ⟨kv, ⟨⟩⟩ mL hB hL ⟨k, hklt, hrem, rfl, rfl, hInv⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  have h4k : (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2)
      (by unfold cecMaxOut at hSOLe; omega)
  have hwOff : wit + BitVec.ofNat 64 (4 * nSubG) + BitVec.ofNat 64 (4 * k) =
      wit + BitVec.ofNat 64 (4 * nSubG + 4 * k) :=
    bv64_add_ofNat wit (by unfold cecMaxOut at hSOLe; omega)
  rw [h4k, hwOff]
  refine ⟨_, loadVal_u32_At (off := 4 * nSubG + 4 * k) (by omega) hWFit hmWit, ?_⟩
  rw [extuw_toBitVec]
  let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
  have hokLt64 : ok < 2 ^ 64 := by have := (rdU32At witBs (4 * nSubG + 4 * k)).toNat_lt; omega
  rw [bv64_ult_ofNat hokLt64 (by unfold cecMaxOut at hOOLe; omega : nOrigO < 2 ^ 64)]
  refine ⟨fun hokOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have hokLt : ok < nOrigO := of_decide_eq_true hokOk
  have h8k : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 k).toNat) = BitVec.ofNat 64 (8 * k) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold cecMaxOut at hSOLe; omega : k < 2 ^ 64)]
  have hsOff0 : sub + BitVec.ofNat 64 (20 + 8 * nSubG) + BitVec.ofNat 64 (8 * k) =
      sub + BitVec.ofNat 64 (20 + 8 * nSubG + 8 * k) :=
    bv64_add_ofNat sub (by unfold cecMaxOut at hSOLe; omega)
  have hsOff1 : sub + BitVec.ofNat 64 (20 + 8 * nSubG + 8 * k) + 4 =
      sub + BitVec.ofNat 64 (20 + 8 * nSubG + 8 * k + 4) :=
    bv64_add_lit sub (20 + 8 * nSubG + 8 * k) 4 (by unfold cecMaxOut at hSOLe; omega)
  rw [h8k, hsOff0]
  refine ⟨_, loadVal_u32_At (off := 20 + 8 * nSubG + 8 * k) (by omega) hSFit hmSub, ?_⟩
  rw [hsOff1]
  refine ⟨_, loadVal_u32_At (off := 20 + 8 * nSubG + 8 * k + 4) (by omega) hSFit hmSub, ?_⟩
  let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
  let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
  rw [bv32_ushr1_eq ql, extuw_toBitVec, bv32_ushr1_eq qr, extuw_toBitVec]
  have hqlLt64 : (ql >>> 1).toNat < 2 ^ 64 := by have := (ql >>> 1).toNat_lt; omega
  have hqrLt64 : (qr >>> 1).toNat < 2 ^ 64 := by have := (qr >>> 1).toNat_lt; omega
  rw [bv64_ult_ofNat hqlLt64 hSNodes64]
  refine ⟨fun hlOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have hlLt : (ql >>> 1).toNat < nPi + 1 + nSubG := of_decide_eq_true hlOk
  rw [bv64_ult_ofNat hqrLt64 hSNodes64]
  refine ⟨fun hrOk => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have hrLt : (qr >>> 1).toNat < nPi + 1 + nSubG := of_decide_eq_true hrOk
  have hnPiBv : (BitVec.ofNat 64 nPi).toNat = nPi := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine stepCall (fun (lql, ()) m1 => mL = m1 ∧ lql = (liftLitRaw nPi witBs ql).toBitVec)
    (hLift (BitVec.ofNat 64 nPi, wit, ql.toBitVec, ()) mL _ X
      ⟨witBs, Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ R,
        by rw [hnPiBv]; unfold cecMaxNodes at hONodes ⊢; omega, hWFit,
        fun hgt => by
          change 4 * ((ql >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
          rw [hnPiBv]; omega,
        hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lql, ⟨⟩⟩ m1 ⟨hm1, hlql⟩ => ?_
  rcases hm1 with rfl; rcases hlql with rfl
  refine stepCall (fun (lqr, ()) m2 => mL = m2 ∧ lqr = (liftLitRaw nPi witBs qr).toBitVec)
    (hLift (BitVec.ofNat 64 nPi, wit, qr.toBitVec, ()) mL _ X
      ⟨witBs, Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ R,
        by rw [hnPiBv]; unfold cecMaxNodes at hONodes ⊢; omega, hWFit,
        fun hgt => by
          change 4 * ((qr >>> 1).toNat - ((BitVec.ofNat 64 nPi).toNat + 1)) + 4 ≤ witBs.length
          rw [hnPiBv]; omega,
        hmWit, ⟨rfl, by rw [hnPiBv]⟩⟩) fun ⟨lqr, ⟨⟩⟩ m2 ⟨hm2, hlqr⟩ => ?_
  rcases hm2 with rfl; rcases hlqr with rfl
  t_wp_unfold
  have h8ok : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 ok).toNat) = BitVec.ofNat 64 (8 * ok) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hokLt64]
  have hoOff0 : orig + BitVec.ofNat 64 (20 + 8 * nOrigG) + BitVec.ofNat 64 (8 * ok) =
      orig + BitVec.ofNat 64 (20 + 8 * nOrigG + 8 * ok) :=
    bv64_add_ofNat orig (by unfold cecMaxOut at hOOLe; omega)
  have hoOff1 : orig + BitVec.ofNat 64 (20 + 8 * nOrigG + 8 * ok) + 4 =
      orig + BitVec.ofNat 64 (20 + 8 * nOrigG + 8 * ok + 4) :=
    bv64_add_lit orig (20 + 8 * nOrigG + 8 * ok) 4 (by unfold cecMaxOut at hOOLe; omega)
  rw [h8ok, hoOff0]
  refine ⟨_, loadVal_u32_At (off := 20 + 8 * nOrigG + 8 * ok) (by omega) hOFit hmOrig, ?_⟩
  rw [hoOff1]
  refine ⟨_, loadVal_u32_At (off := 20 + 8 * nOrigG + 8 * ok + 4) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨fun heqL => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  refine ⟨fun heqR => ?_, fun _ => hQ 0#64 (Or.inl rfl) (fun h => by cases h)⟩
  have heqL' : liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) :=
    UInt32.toBitVec_inj.mp heqL
  have heqR' : liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4) :=
    UInt32.toBitVec_inj.mp heqR
  have hInvNext : invProp (k + 1) := fun j hj => by
    by_cases hjk : j = k
    · subst hjk; exact ⟨hokLt, hlLt, hrLt, heqL', heqR'⟩
    · exact hInv j (by omega)
  unfold cecMaxOut at hSOLe
  rw [bv64_ofNat_add_lit k 1 (by omega : k + 1 < 2 ^ 64),
      bv64_ult_ofNat (by omega : k + 1 < 2 ^ 64) (by omega : nSubO < 2 ^ 64)]
  refine ⟨fun hlt => hL (nSubO - (k + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
      ⟨k + 1, of_decide_eq_true hlt, rfl, rfl, rfl, hInvNext⟩,
    fun hge => ?_⟩
  have heq : k + 1 = nSubO := by have := of_decide_eq_false hge; omega
  exact hB () _ ⟨rfl, heq ▸ hInvNext⟩

/-! ## 5. `check_trim_witness` Specification & WP Proof -/

@[expose] def checkTrimWitnessSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (orig, origLen, sub, subLen, wit, witLen, ()) m Q _ =>
    ∃ (origBs subBs witBs : List UInt8) (R : Mem 64 → Prop),
      origLen.toNat = origBs.length ∧ subLen.toNat = subBs.length ∧ witLen.toNat = witBs.length ∧
      origBs.length ≤ 2 ^ 64 ∧ subBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      (Eq (origBs.At orig) ⋆ Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → TrimWitnessOk origBs subBs witBs) → Q (r, ()) m

public theorem checkTrimWitness_wp (Γ : Env)
    (hGates : ∀ xs m Q X, shardCheckGatesSpec xs m Q X →
      Γ "shard_check_gates" [i64, i64, i64] [i64] xs m Q X)
    (hOuts : ∀ xs m Q X, shardCheckOutsSpec xs m Q X →
      Γ "shard_check_outs" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkTrimWitnessSpec xs m Q X → Func.wp Γ checkTrimWitnessBody xs m Q X := by
  rintro ⟨orig, origLen, sub, subLen, wit, witLen, ⟨⟩⟩ m Q X
    ⟨origBs, subBs, witBs, R, hOL, hSL, hWL, hOFit, hSFit, hWFit, hm, hQ⟩
  have hmOrig : (Eq (origBs.At orig) ⋆ (Eq (subBs.At sub) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmSub : (Eq (subBs.At sub) ⋆ (Eq (origBs.At orig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  let rej := hQ 0#64 (Or.inl rfl) (fun h => by cases h)
  dsimp only [Func.wp, checkTrimWitnessBody]; t_wp_unfold
  rw [show origLen.ult 20 = decide (origBs.length < 20) by simp [BitVec.ult, hOL]]
  refine ⟨fun _ => rej, fun hOge => ?_⟩
  have hO20 : 20 ≤ origBs.length := by have := of_decide_eq_false hOge; omega
  rw [show subLen.ult 20 = decide (subBs.length < 20) by simp [BitVec.ult, hSL]]
  refine ⟨fun _ => rej, fun hSge => ?_⟩
  have hS20 : 20 ≤ subBs.length := by have := of_decide_eq_false hSge; omega
  refine ⟨_, loadVal_u32_At_zero (by omega) hOFit hmOrig, ?_⟩
  refine ⟨fun _ => ?_, fun _ => rej⟩
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨fun _ => ?_, fun _ => rej⟩
  refine ⟨_, loadVal_u32_At_zero (by omega) hSFit hmSub, ?_⟩
  refine ⟨fun hSMag => ?_, fun _ => rej⟩
  have hSMag' : rdU32At subBs 0 = cec2Magic := UInt32.toBitVec_inj.mp hSMag
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hSFit hmSub, ?_⟩
  refine ⟨fun hSVer => ?_, fun _ => rej⟩
  have hSVer' : rdU32At subBs 4 = cec2Version := UInt32.toBitVec_inj.mp hSVer
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hSFit hmSub, ?_⟩
  refine ⟨fun hPiEq => ?_, fun _ => rej⟩
  have hPiEq' : (rdU32At origBs 8).toNat = (rdU32At subBs 8).toNat := by
    have := UInt32.toBitVec_inj.mp hPiEq; exact congrArg UInt32.toNat this
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hOFit hmOrig, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hSFit hmSub, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hSFit hmSub, ?_⟩
  rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, extuw_toBitVec, extuw_toBitVec]
  let nPi := (rdU32At origBs 8).toNat
  let nOrigG := (rdU32At origBs 12).toNat
  let nOrigO := (rdU32At origBs 16).toNat
  let nSubG := (rdU32At subBs 12).toNat
  let nSubO := (rdU32At subBs 16).toNat
  have hPiLt : nPi < 2 ^ 32 := (rdU32At origBs 8).toNat_lt
  have hOGLt : nOrigG < 2 ^ 32 := (rdU32At origBs 12).toNat_lt
  have hOOLt : nOrigO < 2 ^ 32 := (rdU32At origBs 16).toNat_lt
  have hSGLt : nSubG < 2 ^ 32 := (rdU32At subBs 12).toNat_lt
  have hSOLt : nSubO < 2 ^ 32 := (rdU32At subBs 16).toNat_lt
  rw [bv64_ofNat_add_lit nPi 1 (by omega : nPi + 1 < 2 ^ 64),
      bv64_ofNat_add (by omega : nPi + 1 + nOrigG < 2 ^ 64),
      bv64_ult_lit (by omega : nPi + 1 + nOrigG < 2 ^ 64) (by decide : 0x04000000 < 2 ^ 64)]
  refine ⟨fun hON => ?_, fun _ => rej⟩
  have hONodes : nPi + 1 + nOrigG < cecMaxNodes := of_decide_eq_true hON
  rw [bv64_ofNat_add (by omega : nPi + 1 + nSubG < 2 ^ 64),
      bv64_ult_lit (by omega : nPi + 1 + nSubG < 2 ^ 64) (by decide : 0x04000000 < 2 ^ 64)]
  refine ⟨fun hSN => ?_, fun _ => rej⟩
  have hSNodes : nPi + 1 + nSubG < cecMaxNodes := of_decide_eq_true hSN
  rw [bv64_lit_ule (by decide : 1 < 2 ^ 64) (by omega : nOrigO < 2 ^ 64)]
  refine ⟨fun _ => ?_, fun _ => rej⟩
  rw [bv64_ule_lit (by omega : nOrigO < 2 ^ 64) (by decide : 1048576 < 2 ^ 64)]
  refine ⟨fun hOOLe_ => ?_, fun _ => rej⟩
  have hOOLe : nOrigO ≤ cecMaxOut := of_decide_eq_true hOOLe_
  rw [bv64_lit_ule (by decide : 1 < 2 ^ 64) (by omega : nSubO < 2 ^ 64)]
  refine ⟨fun hSONe_ => ?_, fun _ => rej⟩
  have hSONe : 1 ≤ nSubO := of_decide_eq_true hSONe_
  rw [bv64_ule_lit (by omega : nSubO < 2 ^ 64) (by decide : 1048576 < 2 ^ 64)]
  refine ⟨fun hSOLe_ => ?_, fun _ => rej⟩
  have hSOLe : nSubO ≤ cecMaxOut := of_decide_eq_true hSOLe_
  have hoBody : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 (nOrigG + nOrigO)).toNat) =
      BitVec.ofNat 64 (8 * (nOrigG + nOrigO)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nOrigG + nOrigO < 2 ^ 64)]
  rw [bv64_ofNat_add (by omega : nOrigG + nOrigO < 2 ^ 64), hoBody,
      bv64_lit_add_ofNat 20 (8 * (nOrigG + nOrigO)) (by omega)]
  refine ⟨fun hOLEq => ?_, fun _ => rej⟩
  have hOLen : origBs.length = 20 + 8 * nOrigG + 8 * nOrigO := by
    have := congrArg BitVec.toNat hOLEq
    rw [hOL, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 20 + 8 * (nOrigG + nOrigO) < 2 ^ 64)] at this
    omega
  have hsBody : BitVec.ofNat 64 (8 * (BitVec.ofNat 64 (nSubG + nSubO)).toNat) =
      BitVec.ofNat 64 (8 * (nSubG + nSubO)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nSubG + nSubO < 2 ^ 64)]
  rw [bv64_ofNat_add (by omega : nSubG + nSubO < 2 ^ 64), hsBody,
      bv64_lit_add_ofNat 20 (8 * (nSubG + nSubO)) (by omega)]
  refine ⟨fun hSLEq => ?_, fun _ => rej⟩
  have hSLen : subBs.length = 20 + 8 * nSubG + 8 * nSubO := by
    have := congrArg BitVec.toNat hSLEq
    rw [hSL, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 20 + 8 * (nSubG + nSubO) < 2 ^ 64)] at this
    omega
  have hexpWL : (BitVec.ofNat 64 (nSubG + nSubO) <<< 2) =
      BitVec.ofNat 64 (4 * nSubG + 4 * nSubO) := by
    have h1 := bv64_shl_nat (n := nSubG + nSubO) (s := 2) (by omega)
    simpa [Nat.mul_comm, Nat.mul_add] using h1
  rw [hexpWL]
  refine ⟨fun hWLEq => ?_, fun _ => rej⟩
  have hWLen : witBs.length = 4 * nSubG + 4 * nSubO := by
    have := congrArg BitVec.toNat hWLEq
    rw [hWL, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * nSubG + 4 * nSubO < 2 ^ 64)] at this
    exact this
  refine stepCall (fun (rG, ()) m1 => m = m1 ∧ (rG = 0#64 ∨ rG = 1#64) ∧
      (rG = 1#64 → ∀ i < nSubG,
        let oi := (rdU32At witBs (4 * i)).toNat
        let sl := rdU32At subBs (20 + 8 * i)
        let sr := rdU32At subBs (20 + 8 * i + 4)
        oi < nOrigG ∧
        (sl >>> 1).toNat < nPi + 1 + i ∧ (sr >>> 1).toNat < nPi + 1 + i ∧
        liftLitRaw nPi witBs sl = rdU32At origBs (20 + 8 * oi) ∧
        liftLitRaw nPi witBs sr = rdU32At origBs (20 + 8 * oi + 4)))
    (hGates _ m _ X ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      rfl, rfl, rfl, rfl, rfl, hONodes, hSNodes, hOLen, hSLen, hWLen,
      hOFit, hSFit, hWFit, hm, fun r hr hG => ⟨rfl, hr, hG⟩⟩)
    fun ⟨rG, ⟨⟩⟩ m1 ⟨hm1, hrG, hGProp⟩ => ?_
  rcases hm1 with rfl; t_wp_unfold
  refine ⟨fun _ => rej, fun hrGne => ?_⟩
  have hrG1 : rG = 1#64 := by
    rcases hrG with h0 | h1
    · exact absurd h0 hrGne
    · exact h1
  have hGAll := hGProp hrG1
  refine stepCall (fun (rO, ()) m2 => m = m2 ∧ (rO = 0#64 ∨ rO = 1#64) ∧
      (rO = 1#64 → ∀ k < nSubO,
        let ok := (rdU32At witBs (4 * nSubG + 4 * k)).toNat
        let ql := rdU32At subBs (20 + 8 * nSubG + 8 * k)
        let qr := rdU32At subBs (20 + 8 * nSubG + 8 * k + 4)
        ok < nOrigO ∧
        (ql >>> 1).toNat < nPi + 1 + nSubG ∧ (qr >>> 1).toNat < nPi + 1 + nSubG ∧
        liftLitRaw nPi witBs ql = rdU32At origBs (20 + 8 * nOrigG + 8 * ok) ∧
        liftLitRaw nPi witBs qr = rdU32At origBs (20 + 8 * nOrigG + 8 * ok + 4)))
    (hOuts _ m _ X ⟨origBs, subBs, witBs, nPi, nOrigG, nOrigO, nSubG, nSubO, R,
      rfl, rfl, rfl, rfl, rfl, hONodes, hSNodes, hSONe, hSOLe, hOOLe,
      hOLen, hSLen, hWLen, hOFit, hSFit, hWFit, hm, fun r hr hO => ⟨rfl, hr, hO⟩⟩)
    fun ⟨rO, ⟨⟩⟩ m2 ⟨hm2, hrO, hOProp⟩ => ?_
  rcases hm2 with rfl; t_wp_unfold
  exact hQ rO hrO fun hrO1 =>
    trimWitnessRaw_sound hS20 hSMag' hSVer' rfl hPiEq'.symm rfl rfl rfl rfl
      hONodes hSNodes hSONe hSOLe hSLen hWLen hGAll (hOProp hrO1)

/-! ## 6. `check_mask_cover` Specification & WP Proof -/

private theorem rep0_set_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (List.replicate i (0 : UInt8) ++ bs.drop i).set i 0 =
      List.replicate (i + 1) (0 : UInt8) ++ bs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self]
  cases h : bs.drop i with
  | nil => have hge : bs.length ≤ i := List.drop_eq_nil_iff.mp h; omega
  | cons x xs =>
    have htl : bs.drop (i + 1) = xs := by
      have hc := List.drop_eq_getElem_cons hi
      rw [h] at hc; exact (List.cons.inj hc).2.symm
    rw [htl, List.set_cons_zero, List.replicate_succ', List.append_assoc]; rfl

@[expose] def checkMaskCoverSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, bufLen, cov, covLen, ()) m Q _ =>
    ∃ (bufBs : List UInt8) (R : Mem 64 → Prop),
      bufLen.toNat = bufBs.length ∧ bufBs.length ≤ 2 ^ 64 ∧ covLen.toNat ≤ 2 ^ 64 ∧
      (Eq (bufBs.At buf) ⋆ region cov covLen.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → MaskCoverOk bufBs) →
        (Eq (bufBs.At buf) ⋆ region cov covLen.toNat ⋆ R) m' →
        Q (r, ()) m'

public theorem checkMaskCover_wp (Γ : Env) :
    ∀ xs m Q X, checkMaskCoverSpec xs m Q X → Func.wp Γ checkMaskCoverBody xs m Q X := by
  rintro ⟨buf, bufLen, cov, covLen, ⟨⟩⟩ m Q X ⟨bufBs, R, hBL, hBFit, hCFit, hm, hQ⟩
  have hmBuf0 : (Eq (bufBs.At buf) ⋆ (region cov covLen.toNat ⋆ R)) m := sep_ac hm
  let rej := hQ 0#64 m (Or.inl rfl) (fun h => by cases h) hm
  dsimp only [Func.wp, checkMaskCoverBody]; t_wp_unfold
  rw [show bufLen.ult 8 = decide (bufBs.length < 8) by simp [BitVec.ult, hBL]]
  refine ⟨fun _ => rej, fun hGe8 => ?_⟩
  have h8 : 8 ≤ bufBs.length := by have := of_decide_eq_false hGe8; omega
  refine ⟨_, loadVal_u32_At_zero (by omega) hBFit hmBuf0, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hBFit hmBuf0, ?_⟩
  rw [extuw_toBitVec, extuw_toBitVec]
  let nOut := (rdU32At bufBs 0).toNat
  let nEnt := (rdU32At bufBs 4).toNat
  have hnOutLt32 : nOut < 2 ^ 32 := (rdU32At bufBs 0).toNat_lt
  have hnEntLt32 : nEnt < 2 ^ 32 := (rdU32At bufBs 4).toNat_lt
  rw [bv64_ule_lit (by omega : nOut < 2 ^ 64) (by decide : 1048576 < 2 ^ 64)]
  refine ⟨fun hMax => ?_, fun _ => rej⟩
  have hMaxOut : nOut ≤ cecMaxOut := of_decide_eq_true hMax
  rw [show (BitVec.ofNat 64 nOut).ule covLen = decide (nOut ≤ covLen.toNat) by
        rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nOut < 2 ^ 64)]]
  refine ⟨fun hCov => ?_, fun _ => rej⟩
  have hCovLe : nOut ≤ covLen.toNat := of_decide_eq_true hCov
  have heB : (BitVec.ofNat 64 nEnt <<< 2) = BitVec.ofNat 64 (4 * nEnt) := by
    simpa [Nat.mul_comm] using bv64_shl_nat (n := nEnt) (s := 2) (by omega)
  rw [heB, bv64_lit_add_ofNat 8 (4 * nEnt) (by omega)]
  refine ⟨fun hLenEq => ?_, fun _ => rej⟩
  have hBLen : bufBs.length = 8 + 4 * nEnt := by
    have := congrArg BitVec.toNat hLenEq
    rw [hBL, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 + 4 * nEnt < 2 ^ 64)] at this
    exact this
  by_cases hZeroOut : nOut = 0
  · refine ⟨fun _ => hQ 1#64 m (Or.inr rfl) (fun _ =>
        ⟨h8, hMaxOut, hBLen, fun j hj => by change j < nOut at hj; omega⟩) hm,
      fun hne => absurd (show BitVec.ofNat 64 nOut = 0 by rw [hZeroOut]; rfl) hne⟩
  · have hnOutPos : 0 < nOut := Nat.pos_of_ne_zero hZeroOut
    have hnOutNe : BitVec.ofNat 64 nOut ≠ 0 := fun h =>
      hZeroOut (by have := congrArg BitVec.toNat h
                   simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nOut < 2 ^ 64)] at this
                   exact this)
    refine ⟨fun heq => absurd heq hnOutNe, fun _ => ?_⟩
    let Rtail := region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut) ⋆ Eq (bufBs.At buf) ⋆ R
    have hspCov : region cov covLen.toNat =
        (region cov nOut ⋆ region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut)) := by
      have hsum : covLen.toNat = nOut + (covLen.toNat - nOut) := by omega
      have hfit : nOut + (covLen.toNat - nOut) ≤ 2 ^ 64 := by omega
      conv => lhs; rw [hsum]
      exact region_split hfit
    have hmSplit : (region cov nOut ⋆ Rtail) m := by
      have hmC : (region cov covLen.toNat ⋆ Eq (bufBs.At buf) ⋆ R) m := sep_ac hm
      rw [hspCov] at hmC
      dsimp only [Rtail]; exact sep_ac hmC
    have hrejoin : ∀ (cbs : List UInt8) (m1 : Mem 64), cbs.length = nOut →
        (Eq (cbs.At cov) ⋆ Rtail) m1 →
        (Eq (bufBs.At buf) ⋆ region cov covLen.toNat ⋆ R) m1 := by
      intro cbs m1 hclen hm1
      have hreg : (region cov nOut ⋆ Rtail) m1 :=
        sep_mono (fun _ hf => ⟨cbs, hclen, hf.symm⟩) hm1
      dsimp only [Rtail] at hreg
      have h1 : ((region cov nOut ⋆ region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut)) ⋆
          Eq (bufBs.At buf) ⋆ R) m1 := sep_ac hreg
      rw [← hspCov] at h1; exact sep_ac h1
    obtain ⟨bs0, hbs0Len, hm0⟩ := region_sep_elim hmSplit
    refine wp_loop_break_group
      (fun () m1 => (Eq ((List.replicate nOut (0 : UInt8)).At cov) ⋆ Rtail) m1)
      (fun rem (jv, ()) mL => ∃ j : Nat, j < nOut ∧ rem = nOut - j ∧
        jv = BitVec.ofNat 64 j ∧
        (Eq ((List.replicate j (0 : UInt8) ++ bs0.drop j).At cov) ⋆ Rtail) mL)
      (fun _ () m1 hm1 => ?_)
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nOut (0, ()) m ⟨0, hnOutPos, by omega, rfl, by simpa using hm0⟩)
    · dsimp only [Blocks.get_here]; t_wp_unfold
      by_cases hZeroEnt : nEnt = 0
      · refine ⟨fun _ => hQ 0#64 m1 (Or.inl rfl) (fun h => by cases h)
            (hrejoin _ m1 List.length_replicate hm1),
          fun hne => absurd (show BitVec.ofNat 64 nEnt = 0 by rw [hZeroEnt]; rfl) hne⟩
      · have hnEntPos : 0 < nEnt := Nat.pos_of_ne_zero hZeroEnt
        have hnEntNe : BitVec.ofNat 64 nEnt ≠ 0 := fun h =>
          hZeroEnt (by
            have := congrArg BitVec.toNat h
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nEnt < 2 ^ 64)] at this
            exact this)
        refine ⟨fun heq => absurd heq hnEntNe, fun _ => ?_⟩
        let markInv (tCur : Nat) (cbs : List UInt8) : Prop :=
          cbs.length = nOut ∧
          ∀ j (hj : j < cbs.length), cbs[j]'hj ≠ 0 →
            ∃ t < tCur, (rdU32At bufBs (8 + 4 * t)).toNat = j
        refine wp_loop_break_group
          (fun () m2 => ∃ cbs : List UInt8, markInv nEnt cbs ∧ (Eq (cbs.At cov) ⋆ Rtail) m2)
          (fun rem (tv, ()) mL => ∃ (t : Nat) (cbs : List UInt8),
            t < nEnt ∧ rem = nEnt - t ∧ tv = BitVec.ofNat 64 t ∧
            markInv t cbs ∧ (Eq (cbs.At cov) ⋆ Rtail) mL)
          (fun _ () m2 ⟨cbs, hMark, hm2⟩ => ?_)
          ?_
          (fun _ L _ hL => by
            t_wp_unfold
            exact hL nEnt (0, ()) m1 ⟨0, List.replicate nOut 0, hnEntPos, by omega, rfl,
              ⟨List.length_replicate, fun j hj hne => by
                rw [List.getElem_replicate] at hne; exact absurd rfl hne⟩, hm1⟩)
        · dsimp only [Blocks.get_here]
          refine wp_loop_break_group
            (fun () m3 => m2 = m3 ∧ ∀ j (hj : j < cbs.length), cbs[j]'hj ≠ 0)
            (fun rem (jv, ()) mL => ∃ (j : Nat) (hj : j < nOut), rem = nOut - j ∧
              jv = BitVec.ofNat 64 j ∧ m2 = mL ∧
              ∀ i (hi : i < j), cbs[i]'(by rw [hMark.1]; omega) ≠ 0)
            (fun _ () m3 ⟨hm3, hAllNz⟩ => by
              rcases hm3 with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              refine hQ 1#64 m2 (Or.inr rfl) (fun _ => ?_) (hrejoin cbs m2 hMark.1 hm2)
              refine ⟨h8, hMaxOut, hBLen, fun j hj => ?_⟩
              have hjc : j < cbs.length := by rw [hMark.1]; exact hj
              obtain ⟨t, ht, htj⟩ := hMark.2 j hjc (hAllNz j hjc)
              have htLen : t < (parseU32List (bufBs.drop 8)).length := by
                rw [parseU32List_length, List.length_drop, hBLen]; omega
              rw [← htj]
              have hget : (parseU32List (bufBs.drop 8))[t]'htLen =
                  (rdU32At bufBs (8 + 4 * t)).toNat := by
                rw [parseU32List_getElem, rdU32At_drop (by omega)]
              rw [← hget]
              exact List.getElem_mem htLen)
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL nOut (0, ()) m2 ⟨0, hnOutPos, by omega, rfl, rfl,
                fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjlt, hrem, rfl, rfl, hPrev⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          refine ⟨_, loadu8_At (i := j) (by rw [hMark.1]; exact hjlt)
            (by rw [hMark.1]; omega) hm2, ?_⟩
          let b := cbs[j]'(by rw [hMark.1]; exact hjlt)
          have hbZero : b = 0 → BitVec.setWidth 32 (BitVec.ofNat 8 b.toNat) = 0 := by
            intro h; rw [h]; rfl
          refine ⟨fun _ => hQ 0#64 m2 (Or.inl rfl) (fun h => by cases h)
              (hrejoin cbs m2 hMark.1 hm2),
            fun hnz => ?_⟩
          have hbnz : b ≠ 0 := fun h => hnz (hbZero h)
          have hPrevNext :
              ∀ i (hi : i < j + 1), cbs[i]'(by rw [hMark.1]; omega) ≠ 0 := fun i hi => by
            by_cases hij : i = j
            · subst hij; exact hbnz
            · exact hPrev i (by omega)
          rw [bv64_ofNat_add_lit j 1 (by omega : j + 1 < 2 ^ 64),
              bv64_ult_ofNat (by omega : j + 1 < 2 ^ 64) (by omega : nOut < 2 ^ 64)]
          refine ⟨fun hlt => hL (nOut - (j + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
              ⟨j + 1, of_decide_eq_true hlt, rfl, rfl, rfl, hPrevNext⟩,
            fun hge => ?_⟩
          have heq : j + 1 = nOut := by have := of_decide_eq_false hge; omega
          exact hB () _ ⟨rfl, fun i hi => hPrevNext i (by rw [hMark.1] at hi; omega)⟩
        · rintro B L rem ⟨tv, ⟨⟩⟩ mL hB hL ⟨t, cbs, htlt, hrem, rfl, hMark, hmL⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          have h4t : (BitVec.ofNat 64 t <<< 2) = BitVec.ofNat 64 (4 * t) := by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := t) (s := 2) (by omega)
          have hbufOff : buf + 8 + BitVec.ofNat 64 (4 * t) =
              buf + BitVec.ofNat 64 (8 + 4 * t) := bv64_lit_add buf 8 (4 * t) (by omega)
          have hmBuf : (Eq (bufBs.At buf) ⋆
              (Eq (cbs.At cov) ⋆ region (cov + BitVec.ofNat 64 nOut) (covLen.toNat - nOut) ⋆ R))
              mL := by dsimp only [Rtail] at hmL; exact sep_ac hmL
          rw [h4t, hbufOff]
          refine ⟨_, loadVal_u32_At (off := 8 + 4 * t) (by omega) hBFit hmBuf, ?_⟩
          rw [extuw_toBitVec]
          let idx := (rdU32At bufBs (8 + 4 * t)).toNat
          have hidxLt64 : idx < 2 ^ 64 := by have := (rdU32At bufBs (8 + 4 * t)).toNat_lt; omega
          rw [bv64_ult_ofNat hidxLt64 (by omega : nOut < 2 ^ 64)]
          refine ⟨fun hIn => ?_, fun _ => ?_⟩
          · have hidxLt : idx < nOut := of_decide_eq_true hIn
            obtain ⟨hok, hmNext⟩ := store_u8_At (i := idx) 1#8
              (by rw [hMark.1]; exact hidxLt) (by rw [hMark.1]; omega) hmL
            have hMarkNext : markInv (t + 1) (cbs.set idx (UInt8.ofBitVec 1#8)) := by
              refine ⟨by simp [hMark.1], fun j hj hne => ?_⟩
              by_cases hjIdx : j = idx
              · subst hjIdx; exact ⟨t, Nat.lt_succ_self t, rfl⟩
              · rw [List.getElem_set_ne (Ne.symm hjIdx)] at hne
                obtain ⟨t', ht', hteq⟩ := hMark.2 j (by simpa using hj) hne
                exact ⟨t', Nat.lt_succ_of_lt ht', hteq⟩
            rw [bv64_ofNat_add_lit t 1 (by omega : t + 1 < 2 ^ 64),
                bv64_ult_ofNat (by omega : t + 1 < 2 ^ 64) (by omega : nEnt < 2 ^ 64)]
            refine ⟨hok, fun hlt =>
                hL (nEnt - (t + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
                ⟨t + 1, _, of_decide_eq_true hlt, rfl, rfl, hMarkNext, hmNext⟩,
              fun hge => ?_⟩
            have heq : t + 1 = nEnt := by have := of_decide_eq_false hge; omega
            exact hB () _ ⟨_, heq ▸ hMarkNext, hmNext⟩
          · have hMarkNext : markInv (t + 1) cbs :=
              ⟨hMark.1, fun j hj hne => by
                obtain ⟨t', ht', hteq⟩ := hMark.2 j hj hne
                exact ⟨t', Nat.lt_succ_of_lt ht', hteq⟩⟩
            rw [bv64_ofNat_add_lit t 1 (by omega : t + 1 < 2 ^ 64),
                bv64_ult_ofNat (by omega : t + 1 < 2 ^ 64) (by omega : nEnt < 2 ^ 64)]
            refine ⟨fun hlt => hL (nEnt - (t + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
                ⟨t + 1, cbs, of_decide_eq_true hlt, rfl, rfl, hMarkNext, hmL⟩,
              fun hge => ?_⟩
            have heq : t + 1 = nEnt := by have := of_decide_eq_false hge; omega
            exact hB () _ ⟨cbs, heq ▸ hMarkNext, hmL⟩
    · rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjlt, hrem, rfl, hmL⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      have hcurLen : (List.replicate j (0 : UInt8) ++ bs0.drop j).length = nOut := by
        simp [hbs0Len]; omega
      obtain ⟨hok, hmNext⟩ := store_u8_At (i := j) 0#8 (by rw [hcurLen]; exact hjlt)
        (by rw [hcurLen]; omega) hmL
      rw [show UInt8.ofBitVec 0#8 = (0 : UInt8) from rfl, rep0_set_step bs0 j (by omega)] at hmNext
      rw [bv64_ofNat_add_lit j 1 (by omega : j + 1 < 2 ^ 64),
          bv64_ult_ofNat (by omega : j + 1 < 2 ^ 64) (by omega : nOut < 2 ^ 64)]
      refine ⟨hok, fun hlt => hL (nOut - (j + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
          ⟨j + 1, of_decide_eq_true hlt, rfl, rfl, hmNext⟩,
        fun hge => ?_⟩
      have heq : j + 1 = nOut := by have := of_decide_eq_false hge; omega
      rw [heq, List.drop_of_length_le (by omega), List.append_nil] at hmNext
      exact hB () _ hmNext

/-! ## 7. Verified `Env`, `ModuleOk`, and Arch-Free `QbeUnit` (`<= std3`) -/

@[expose] def shardCoverEnv : Env :=
  fun f as bs => match f, as, bs with
    | "shard_lift_lit", [.bits 64, .bits 64, .bits 32], [.bits 32] => shardLiftLitSpec
    | "shard_check_gates", [.bits 64, .bits 64, .bits 64], [.bits 64] => shardCheckGatesSpec
    | "shard_check_outs", [.bits 64, .bits 64, .bits 64], [.bits 64] => shardCheckOutsSpec
    | "check_trim_witness",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        checkTrimWitnessSpec
    | "check_mask_cover", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        checkMaskCoverSpec
    | _, _, _ => fun _ _ _ _ => False

public theorem shardCoverMod_acyclic : shardCoverMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem shardLiftLit_wf : Fn.Wf shardLiftLitFn := by t_wf_reify
public theorem shardCheckGates_wf : Fn.Wf shardCheckGatesFn := by t_wf_reify
public theorem shardCheckOuts_wf : Fn.Wf shardCheckOutsFn := by t_wf_reify
public theorem checkTrimWitness_wf : Fn.Wf checkTrimWitnessFn := by t_wf_reify
public theorem checkMaskCover_wf : Fn.Wf checkMaskCoverFn := by t_wf_reify

public theorem shardCoverMod_fn_wf : ∀ fn ∈ shardCoverMod.fns, fn.Wf := by
  intro fn hfn
  simp only [shardCoverMod, shardCoverFns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl
  · exact shardLiftLit_wf
  · exact shardCheckGates_wf
  · exact shardCheckOuts_wf
  · exact checkTrimWitness_wf
  · exact checkMaskCover_wf

public theorem shardCoverMod_ok : ModuleOk shardCoverEnv shardCoverMod :=
  Module.moduleOk_of_checkAcyclic shardCoverMod_acyclic shardCoverMod_fn_wf
    (fun _ h xs m Q X hc => by
      simp only [shardCoverMod, shardCoverFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact shardLiftLit_wp shardCoverEnv xs m Q X hc
      · exact shardCheckGates_wp shardCoverEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact shardCheckOuts_wp shardCoverEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact checkTrimWitness_wp shardCoverEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          xs m Q X hc
      · exact checkMaskCover_wp shardCoverEnv xs m Q X hc)

/-- Arch-free verified `QbeUnit` for native `ShardCover` witness & coverage checking. -/
@[expose] def shardCoverUnit : QbeUnit :=
  ⟨shardCoverMod, shardCoverEnv, shardCoverMod_ok⟩

end

end LeanQbe.T.Examples.Cec.ShardCoverNative
