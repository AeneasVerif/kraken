module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0
public import LeanQbe.T.Wf
import LeanQbe.T.CopyWidenLemmas0b
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas
import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.StepSimp
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import Kraken.Mem

/-!
# Soundness Helpers for `LeanQbe.T.CopyWiden` (Part 1: Byte Algebra & Symbolic Matcher WP)

Proves:
1. Byte-level `loadVal`/`storeMem`/`loadBytes`/`storeBytes` framing and disjointness commutation.
2. Concrete copy-stream disjointness invariant `CopyDisjInv` (`copyDisjInv_step2`) and
   2-element wide-step vs 2× scalar-step equivalence (`wideStep_eq_two_scalarSteps`).
3. Width-parametric symbolic evaluator and copy-body matcher soundness (`evalSymOp_wp`,
   `argToSym_cmpU_wp`, `matchCopyBody_spec`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace CopyWiden

/-! ## Section 1: Byte-Level Memory Equivalence & Disjointness Algebra -/

private theorem mapM_id_length : ∀ (l : List (Option UInt8)) (ys : List UInt8),
    List.mapM id l = some ys → ys.length = l.length
  | [], ys, hy => by cases hy; rfl
  | none :: _, ys, hy => by simp at hy
  | some _ :: xs, ys, hy => by
    simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] at hy
    cases hrest : List.mapM id xs with
    | none => simp [hrest] at hy
    | some rs => rw [hrest] at hy; cases hy; simp [mapM_id_length xs rs hrest]

public theorem loadBytes_length {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) : bs.length = n := by
  rw [mem_loadBytes_def] at h
  simpa [List.length_map, List.length_range] using mapM_id_length _ bs h

public theorem loadBytes_add (m : Mem 64) (a : BitVec 64) (n1 n2 : Nat) :
    m.loadBytes a (n1 + n2) =
      (m.loadBytes a n1).bind fun bs1 =>
      (m.loadBytes (a + BitVec.ofNat 64 n1) n2).map fun bs2 => bs1 ++ bs2 := by
  simp only [mem_loadBytes_def]
  rw [List.range_add, List.map_append, List.mapM_append, List.map_map]
  have hmap2 : ((List.range n2).map (fun x => m.get? (a + BitVec.ofNat 64 (n1 + x)))) =
      ((List.range n2).map fun x => m.get? (a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 x)) := by
    apply List.map_congr_left; intro x _
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  change (List.mapM id (List.map (fun i => m.get? (a + BitVec.ofNat 64 i)) (List.range n1)) >>=
    fun bs1 =>
      List.mapM id (List.map (fun x => m.get? (a + BitVec.ofNat 64 (n1 + x))) (List.range n2)) >>=
        fun bs2 => pure (bs1 ++ bs2)) = _
  rw [hmap2]
  cases List.mapM id (List.map (fun i => m.get? (a + BitVec.ofNat 64 i)) (List.range n1)) with
  | none => rfl
  | some _ =>
    cases List.mapM id
        (List.map (fun x => m.get? (a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 x))
          (List.range n2)) <;> simp

private theorem mapM_id_getElem : ∀ (l : List (Option UInt8)) (ys : List UInt8),
    List.mapM id l = some ys → ∀ j (hj : j < l.length) (hy : j < ys.length), l[j] = some ys[j]
  | [], _, _, _, hj, _ => by cases hj
  | none :: _, _, hmy, _, _, _ => by simp at hmy
  | some _ :: xs, ys, hmy, j, hj, hy => by
    simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hmy
    cases hrest : List.mapM id xs with
    | none => simp [hrest] at hmy
    | some rs =>
      rw [hrest] at hmy; cases hmy
      cases j with
      | zero => rfl
      | succ j' => exact mapM_id_getElem xs rs hrest j' (by simpa using hj) (by simpa using hy)

private theorem loadBytes_of_forall_get? (m : Mem 64) (a : BitVec 64) :
    ∀ k (ys : List UInt8) (hy : ys.length = k),
      (∀ i (hi : i < k), m.get? (a + BitVec.ofNat 64 i) = some (ys[i]'(hy.symm ▸ hi))) →
      m.loadBytes a k = some ys
  | 0, [], _, _ => by simp [mem_loadBytes_def]
  | 0, _ :: _, hy, _ => by simp at hy
  | k + 1, ys, hy, hget => by
    have hsplit : ys = ys.take k ++ [ys[k]'(by omega)] := by
      have := List.take_append_drop k ys
      have hdrop : ys.drop k = [ys[k]'(by omega)] := List.ext_getElem (by simp [hy])
        fun j _ hj2 => by
          have hj0 : j = 0 := by simpa using hj2
          subst hj0; simp [List.getElem_drop]
      rw [hdrop] at this; exact this.symm
    rw [loadBytes_add, loadBytes_of_forall_get? m a k (ys.take k) (by simp [hy])
      (fun i hi => by simpa [List.getElem_take] using hget i (by omega))]
    have h1 : m.loadBytes (a + BitVec.ofNat 64 k) 1 = some [ys[k]'(by omega)] := by
      simp only [mem_loadBytes_def, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
        List.mapM_cons, List.mapM_nil, id_eq, Option.bind_eq_bind, Option.pure_def]
      rw [hget k (by omega)]; rfl
    simp [h1, hsplit.symm]

public theorem loadBytes_eq_some_iff_get? {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8} :
    m.loadBytes a n = some bs ↔
      ∃ hlen : bs.length = n, ∀ i (hi : i < n), m.get? (a + BitVec.ofNat 64 i) =
        some (bs[i]'(hlen.symm ▸ hi)) := by
  constructor
  · intro h
    have hlen := loadBytes_length h
    refine ⟨hlen, fun i hi => ?_⟩
    rw [mem_loadBytes_def] at h
    simpa [List.getElem_map, List.getElem_range] using
      mapM_id_getElem _ bs h i (by simp [hi]) (by omega)
  · rintro ⟨hlen, hall⟩; exact loadBytes_of_forall_get? m a n bs hlen hall

public theorem loadVal_nonBool_spec {m : Mem 64} {t : Ty} (hnb : t ≠ .bool)
    (hsize : t.size = 8 * t.bytes) {a : BitVec 64} {v : Val t}
    (hl : loadVal m t a = some v) :
    ∃ bs : List UInt8, m.loadBytes a t.bytes = some bs ∧ bs.length = t.bytes ∧
      ∀ m' dst, storeMem m' t dst v = m'.storeBytes dst bs := by
  dsimp only [loadVal] at hl
  rw [mem_loadInt_def] at hl
  cases hlb : m.loadBytes a t.bytes with
  | none => rw [hlb] at hl; cases hl
  | some bs =>
    rw [hlb] at hl
    have hlen := loadBytes_length hlb
    have hswOfInt : ∀ {m n : Nat} (h : m = n) (z : Int),
        (BitVec.ofInt m z).setWidth n = BitVec.ofInt n z := by
      intro _ _ h z; subst h; exact BitVec.setWidth_eq _
    have hsw : (toBits t v).setWidth (8 * t.bytes) = BitVec.ofInt (8 * t.bytes) (Int.ofBytes bs) :=
      by
      cases t with
      | bool => exact absurd rfl hnb
      | bits _ | float _ =>
        simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hl
        subst hl; dsimp only [toBits, ofBits]; exact hswOfInt hsize _
      | pair x y =>
        simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hl
        subst hl
        rw [toBits_ofBits (.pair x y) (BitVec.ofInt (x.size + y.size) (Int.ofBytes bs))]
        exact hswOfInt hsize _
    refine ⟨bs, rfl, hlen, fun m' dst => ?_⟩
    rw [storeMem_eq_storeBytes, hsw, BitVec.toInt_ofInt]
    have hpow : (2 : Nat) ^ (8 * t.bytes) = 256 ^ t.bytes := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    rw [hpow, Int.toBytes_bmod_ofBytes t.bytes bs hlen]

public theorem loadVal_of_loadBytes_nonBool {m : Mem 64} {t : Ty} (hnb : t ≠ .bool)
    {a : BitVec 64} {bs : List UInt8} (hlb : m.loadBytes a t.bytes = some bs) :
    ∃ v, loadVal m t a = some v := by
  dsimp only [loadVal]; rw [mem_loadInt_def, hlb]
  cases t <;> first | exact absurd rfl hnb | exact ⟨_, rfl⟩

public theorem storeBytes_get?_of_not_mem (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (q : BitVec 64) (h : ∀ j < bs.length, q ≠ a + BitVec.ofNat 64 j) :
    (m.storeBytes a bs).get? q = m.get? q := by
  simp only [mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  have hnot : q ∉ bs.At a := fun hm => let ⟨j, hj, he⟩ := (mem_At_iff bs a q).1 hm; h j hj he
  rw [Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or]

public theorem loadBytes_congr {m1 m2 : Mem 64} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, m1.get? (a + BitVec.ofNat 64 i) = m2.get? (a + BitVec.ofNat 64 i)) :
    m1.loadBytes a n = m2.loadBytes a n := by
  simp only [mem_loadBytes_def]; congr 1
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

public theorem loadBytes_storeBytes_disjoint (m : Mem 64) (a b : BitVec 64) (n : Nat)
    (bs : List UInt8)
    (hdisj : ∀ i < n, ∀ j < bs.length, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.storeBytes b bs).loadBytes a n = m.loadBytes a n :=
  loadBytes_congr fun i hi => storeBytes_get?_of_not_mem m b bs _ (hdisj i hi)

public theorem storeBytes_comm_disjoint (m : Mem 64) (a b : BitVec 64) (bs1 bs2 : List UInt8)
    (hdisj : ∀ i < bs1.length, ∀ j < bs2.length, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.storeBytes a bs1).storeBytes b bs2 = (m.storeBytes b bs2).storeBytes a bs1 := by
  apply Std.ExtHashMap.ext_getElem?; intro q
  simp only [mem_storeBytes_def, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  by_cases ha : q ∈ bs1.At a
  · obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs1 a q).1 ha
    have hnb : a + BitVec.ofNat 64 i ∉ bs2.At b := fun hb =>
      let ⟨j, hj, heq⟩ := (mem_At_iff bs2 b _).1 hb; hdisj i hi j hj heq
    rw [Std.ExtHashMap.getElem?_eq_none hnb]; simp [Option.none_or]
  · rw [Std.ExtHashMap.getElem?_eq_none ha]; simp [Option.none_or]

public theorem storeBytes_preserves_dom (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (hmem : ∀ j < bs.length, (m.get? (a + BitVec.ofNat 64 j)).isSome = true) (q : BitVec 64) :
    ((m.storeBytes a bs).get? q).isSome = (m.get? q).isSome := by
  simp only [mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  by_cases hkb : q ∈ bs.At a
  · obtain ⟨j, hj, rfl⟩ := (mem_At_iff bs a q).1 hkb
    have hm := hmem j hj; rw [Std.ExtHashMap.get?_eq_getElem?] at hm
    cases hk1 : m[a + BitVec.ofNat 64 j]? with | none => simp [hk1] at hm | some _ => simp
  · rw [Std.ExtHashMap.getElem?_eq_none hkb, Option.none_or]

public theorem storeOk_of_dom {m1 m2 : Mem 64}
    (hdom : ∀ q, (m1.get? q).isSome = (m2.get? q).isSome) (t : Ty) (a : BitVec 64) :
    storeOk m1 t a ↔ storeOk m2 t a := by
  simp only [storeOk_iff_forall_mem, hdom]

/-- Little-endian 4-byte representation of a 32-bit constant. -/
@[expose] public def u32Bytes (c : BitVec 32) : List UInt8 :=
  Int.toBytes 4 c.toInt

public theorem u32Bytes_length (c : BitVec 32) : (u32Bytes c).length = 4 := rfl

private theorem storeMem_i32_eq_u32Bytes (m : Mem 64) (a : BitVec 64) (c : BitVec 32) :
    storeMem m i32 a c = m.storeBytes a (u32Bytes c) := by
  rw [storeMem_eq_storeBytes]; rfl

private theorem splatU32To64_eq_or (c : BitVec 32) :
    splatU32To64 c = c.setWidth 64 ||| (c.setWidth 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [splatU32To64, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · by_cases h32 : i < 32
    · simp [h64, h32]
    · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
  · simp [h64, show ¬(i < 32) by omega]

public theorem storeMem_i64_splatU32 (m : Mem 64) (a : BitVec 64) (c : BitVec 32) :
    storeMem m i64 a (splatU32To64 c) = m.storeBytes a (u32Bytes c ++ u32Bytes c) := by
  rw [storeMem_eq_storeBytes, splatU32To64_eq_or]
  have hsp := (ZeroPeel.splatVal64_spec (t := i32) c (shift := 2)
    (fill64 := c.setWidth 64 ||| (c.setWidth 64 <<< 32)) rfl).2.2.2
  rw [show (8 >>> 2) = 2 from rfl, List.replicate_succ, List.replicate_succ, List.replicate_zero,
    List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil] at hsp
  change m.storeBytes a (Int.toBytes 8 (c.setWidth 64 ||| (c.setWidth 64 <<< 32)).toInt) = _
  rw [hsp]; rfl

/-! ## Section 2: Concrete Copy-Stream Semantics & Wide-Step Equivalence -/

public structure ConcCopyStream where
  is64 : Bool
  srcBase : BitVec 64
  srcOff : BitVec 64
  srcIvIdx : Nat
  dstBase : BitVec 64
  dstOff : BitVec 64
  dstIvIdx : Nat

@[expose] public def ConcCopyStream.shift (s : ConcCopyStream) : Nat := if s.is64 then 3 else 2
@[expose] public def ConcCopyStream.elemBytes (s : ConcCopyStream) : Nat := if s.is64 then 8 else 4

@[expose] public def ConcCopyStream.srcPtr (s : ConcCopyStream) (w : Nat) (isTwo : Bool)
    (ivs : Tup Val (ivSig w isTwo)) : BitVec 64 :=
  s.srcBase + ((ivTupVal64 w isTwo ivs s.srcIvIdx + s.srcOff) <<< s.shift)

@[expose] public def ConcCopyStream.dstPtr (s : ConcCopyStream) (w : Nat) (isTwo : Bool)
    (ivs : Tup Val (ivSig w isTwo)) : BitVec 64 :=
  s.dstBase + ((ivTupVal64 w isTwo ivs s.dstIvIdx + s.dstOff) <<< s.shift)

@[expose] public def IntervalNoWrap (lo : BitVec 64) (len : Nat) : Prop :=
  lo.toNat + len < 2 ^ 64

@[expose] public def IntervalsDisj (loA : BitVec 64) (lenA : Nat) (loB : BitVec 64) (lenB : Nat) :
    Prop :=
  loA.toNat + lenA ≤ loB.toNat ∨ loB.toNat + lenB ≤ loA.toNat

private theorem interval_addr_ne {loA loB : BitVec 64} {lenA lenB i j : Nat}
    (hA : IntervalNoWrap loA lenA) (hB : IntervalNoWrap loB lenB)
    (hD : IntervalsDisj loA lenA loB lenB) (hi : i < lenA) (hj : j < lenB) :
    loA + BitVec.ofNat 64 i ≠ loB + BitVec.ofNat 64 j := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  unfold IntervalNoWrap at hA hB
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  rcases hD with h | h <;> omega

public theorem interval_sub_addr_ne {loA loB : BitVec 64}
    {lenA lenB offA lenA' offB lenB' i j : Nat}
    (hA : IntervalNoWrap loA lenA) (hB : IntervalNoWrap loB lenB)
    (hD : IntervalsDisj loA lenA loB lenB)
    (hsubA : offA + lenA' ≤ lenA) (hsubB : offB + lenB' ≤ lenB)
    (hi : i < lenA') (hj : j < lenB') :
    (loA + BitVec.ofNat 64 offA) + BitVec.ofNat 64 i ≠
      (loB + BitVec.ofNat 64 offB) + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact interval_addr_ne hA hB hD (by omega) (by omega)

public theorem intervalNoWrap_of_ule {lo : BitVec 64} {len : Nat}
    (hlen : len < 2 ^ 64) (hule : lo ≤ lo + BitVec.ofNat 64 len) :
    IntervalNoWrap lo len := by
  unfold IntervalNoWrap
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at hule
  by_cases hlt : lo.toNat + len < 2 ^ 64
  · exact hlt
  · have hlo : lo.toNat < 2 ^ 64 := lo.isLt
    have hmod : (lo.toNat + len) % 2 ^ 64 = lo.toNat + len - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

public theorem intervalsDisj_of_or_ule {loA loB : BitVec 64} {lenA lenB : Nat}
    (hA : IntervalNoWrap loA lenA) (hB : IntervalNoWrap loB lenB)
    (hor : (loA + BitVec.ofNat 64 lenA ≤ loB) ∨ (loB + BitVec.ofNat 64 lenB ≤ loA)) :
    IntervalsDisj loA lenA loB lenB := by
  unfold IntervalNoWrap at hA hB
  unfold IntervalsDisj
  rcases hor with h | h
  · left
    rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lenA < 2 ^ 64), Nat.mod_eq_of_lt hA] at h
    exact h
  · right
    rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lenB < 2 ^ 64), Nat.mod_eq_of_lt hB] at h
    exact h

@[expose] public def IvNoWrap (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo)) (rem : Nat) :
    Prop :=
  (w = 32 ∨ w = 64) ∧
  (w = 32 → ∀ idx, idx < numIVs isTwo → (ivTupVal w isTwo ivs idx).toNat + rem ≤ 2 ^ 32)

private theorem ivTupVal64_add_of_noWrap {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem k : Nat} (hnw : IvNoWrap w isTwo ivs rem)
    (hk : k < rem) {idx : Nat} (hidx : idx < numIVs isTwo) :
    ivTupVal64 w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w k)) idx =
      ivTupVal64 w isTwo ivs idx + BitVec.ofNat 64 k := by
  unfold ivTupVal64; rw [ivTupVal_add]
  rcases hnw.1 with rfl | rfl
  · have hsum := hnw.2 rfl idx hidx
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hv : (ivTupVal 32 isTwo ivs idx).toNat < 2 ^ 32 := (ivTupVal 32 isTwo ivs idx).isLt
    have hk32 : k < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
  · simp [BitVec.setWidth_eq]

public theorem ptr_add_step {s : ConcCopyStream} {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem k : Nat}
    (hnw : IvNoWrap w isTwo ivs rem) (hk : k < rem)
    (hsrc : s.srcIvIdx < numIVs isTwo) (hdst : s.dstIvIdx < numIVs isTwo) :
    s.srcPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w k)) =
      s.srcPtr w isTwo ivs + BitVec.ofNat 64 (k * s.elemBytes) ∧
    s.dstPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w k)) =
      s.dstPtr w isTwo ivs + BitVec.ofNat 64 (k * s.elemBytes) := by
  have hsh : ∀ (base off iv : BitVec 64) (is64 : Bool),
      base + (((iv + BitVec.ofNat 64 k) + off) <<< (if is64 then 3 else 2)) =
        (base + ((iv + off) <<< (if is64 then 3 else 2))) +
          BitVec.ofNat 64 (k * (if is64 then 8 else 4)) := by
    intro base off iv is64
    have h1 : (iv + BitVec.ofNat 64 k) + off = (iv + off) + BitVec.ofNat 64 k := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) off, ← BitVec.add_assoc]
    rw [h1, bv64_shl_add, BitVec.add_assoc, bv64_ofNat_shl]
    cases is64 <;> simp
  exact ⟨by dsimp only [ConcCopyStream.srcPtr, ConcCopyStream.shift, ConcCopyStream.elemBytes]
            rw [ivTupVal64_add_of_noWrap hnw hk hsrc]; exact hsh s.srcBase s.srcOff _ s.is64,
    by dsimp only [ConcCopyStream.dstPtr, ConcCopyStream.shift, ConcCopyStream.elemBytes]
       rw [ivTupVal64_add_of_noWrap hnw hk hdst]; exact hsh s.dstBase s.dstOff _ s.is64⟩

@[expose] public def CopyDisjInv (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (rem : Nat) (streams : List ConcCopyStream) : Prop :=
  IvNoWrap w isTwo ivs rem ∧
  rem < 2 ^ 60 ∧
  (∀ s ∈ streams,
    s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo ∧
    IntervalNoWrap (s.srcPtr w isTwo ivs) (rem * s.elemBytes) ∧
    IntervalNoWrap (s.dstPtr w isTwo ivs) (rem * s.elemBytes)) ∧
  (∀ s1 ∈ streams, ∀ s2 ∈ streams,
    IntervalsDisj (s1.srcPtr w isTwo ivs) (rem * s1.elemBytes)
      (s2.dstPtr w isTwo ivs) (rem * s2.elemBytes)) ∧
  (∀ i j (hi : i < streams.length) (hj : j < streams.length), i ≠ j →
    IntervalsDisj (streams[i].dstPtr w isTwo ivs) (rem * streams[i].elemBytes)
      (streams[j].dstPtr w isTwo ivs) (rem * streams[j].elemBytes))

public theorem copyDisjInv_step2 {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {rem : Nat} {streams : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem streams) (hge : 2 ≤ rem) :
    CopyDisjInv w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) (rem - 2) streams := by
  rcases hinv with ⟨hnw, hrem60, hst, hsd, hdd⟩
  by_cases hrem2 : rem = 2
  · subst hrem2
    refine ⟨⟨hnw.1, fun hw32 idx _ => ?_⟩, by omega,
      fun s hs => by
        have ⟨hsi, hdi, _, _⟩ := hst s hs
        exact ⟨hsi, hdi, by unfold IntervalNoWrap; simpa using (s.srcPtr w isTwo _).isLt,
          by unfold IntervalNoWrap; simpa using (s.dstPtr w isTwo _).isLt⟩,
      fun _ _ _ _ => by unfold IntervalsDisj; simp; omega,
      fun _ _ _ _ _ => by unfold IntervalsDisj; simp; omega⟩
    subst hw32
    have hlt := (ivTupVal 32 isTwo (ivTupAdd 32 isTwo ivs (BitVec.ofNat 32 2)) idx).isLt
    omega
  · have hlt2 : 2 < rem := by omega
    have hnw' : IvNoWrap w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) (rem - 2) := by
      refine ⟨hnw.1, fun hw32 idx hidx => ?_⟩
      subst hw32; have h0 := hnw.2 rfl idx hidx
      rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, show 2 % 2 ^ 32 = 2 by decide,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hptr : ∀ s ∈ streams,
        s.srcPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) =
          s.srcPtr w isTwo ivs + BitVec.ofNat 64 (2 * s.elemBytes) ∧
        s.dstPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) =
          s.dstPtr w isTwo ivs + BitVec.ofNat 64 (2 * s.elemBytes) := fun s hs => by
      have ⟨hsi, hdi, _, _⟩ := hst s hs; exact ptr_add_step hnw hlt2 hsi hdi
    have hshiftNW : ∀ (lo : BitVec 64) (eb : Nat),
        IntervalNoWrap lo (rem * eb) →
        (lo + BitVec.ofNat 64 (2 * eb)).toNat = lo.toNat + 2 * eb ∧
        IntervalNoWrap (lo + BitVec.ofNat 64 (2 * eb)) ((rem - 2) * eb) := by
      intro lo eb hlo
      unfold IntervalNoWrap at hlo ⊢
      have hmul : 2 * eb + (rem - 2) * eb = rem * eb := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hge]
      have hsum : (lo + BitVec.ofNat 64 (2 * eb)).toNat = lo.toNat + 2 * eb := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact ⟨hsum, by omega⟩
    have hshiftDisj : ∀ {lo1 lo2 : BitVec 64} {eb1 eb2 : Nat},
        IntervalNoWrap lo1 (rem * eb1) → IntervalNoWrap lo2 (rem * eb2) →
        IntervalsDisj lo1 (rem * eb1) lo2 (rem * eb2) →
        IntervalsDisj (lo1 + BitVec.ofNat 64 (2 * eb1)) ((rem - 2) * eb1)
          (lo2 + BitVec.ofNat 64 (2 * eb2)) ((rem - 2) * eb2) := by
      intro lo1 lo2 eb1 eb2 hnw1 hnw2 hd
      have h1 := (hshiftNW _ _ hnw1).1
      have h2 := (hshiftNW _ _ hnw2).1
      have hm1 : 2 * eb1 + (rem - 2) * eb1 = rem * eb1 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hge]
      have hm2 : 2 * eb2 + (rem - 2) * eb2 = rem * eb2 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hge]
      unfold IntervalsDisj at hd ⊢; rw [h1, h2]
      rcases hd with h | h
      · left; omega
      · right; omega
    refine ⟨hnw', by omega, ?_, ?_, ?_⟩
    · intro s hs
      have ⟨hsi, hdi, hsnw, hdnw⟩ := hst s hs
      have ⟨hps, hpd⟩ := hptr s hs
      rw [hps, hpd]
      exact ⟨hsi, hdi, (hshiftNW _ _ hsnw).2, (hshiftNW _ _ hdnw).2⟩
    · intro s1 hs1 s2 hs2
      rw [(hptr s1 hs1).1, (hptr s2 hs2).2]
      exact hshiftDisj (hst s1 hs1).2.2.1 (hst s2 hs2).2.2.2 (hsd s1 hs1 s2 hs2)
    · intro i j hi hj hne
      have hs1 := List.getElem_mem hi
      have hs2 := List.getElem_mem hj
      rw [(hptr _ hs1).2, (hptr _ hs2).2]
      exact hshiftDisj (hst _ hs1).2.2.2 (hst _ hs2).2.2.2 (hdd i j hi hj hne)

@[expose] public def applyCopyBytes (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) : List ConcCopyStream → Mem 64 → Mem 64
  | [], m => m
  | s :: rest, m =>
    match m0.loadBytes (s.srcPtr w isTwo ivs) s.elemBytes with
    | some bs => applyCopyBytes w isTwo ivs m0 rest (m.storeBytes (s.dstPtr w isTwo ivs) bs)
    | none => applyCopyBytes w isTwo ivs m0 rest m

/-- Apply one scalar iteration of copy streams followed by optional single-stream `u32` poison. -/
@[expose] public def applyCopyPoisonBytes (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) (streams : List ConcCopyStream) (poison? : Option (BitVec 32)) (m : Mem 64) :
    Mem 64 :=
  let m1 := applyCopyBytes w isTwo ivs m0 streams m
  match streams, poison? with
  | [s], some c => m1.storeBytes (s.srcPtr w isTwo ivs) (u32Bytes c)
  | _, _ => m1

public theorem applyCopyPoisonBytes_none (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) (streams : List ConcCopyStream) (m : Mem 64) :
    applyCopyPoisonBytes w isTwo ivs m0 streams none m =
      applyCopyBytes w isTwo ivs m0 streams m := by
  dsimp only [applyCopyPoisonBytes]
  cases streams with
  | nil => rfl
  | cons _ r => cases r <;> rfl

@[expose] public def applyWideCopyBytes (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) : List ConcCopyStream → Mem 64 → Mem 64
  | [], m => m
  | s :: rest, m =>
    match m0.loadBytes (s.srcPtr w isTwo ivs) (2 * s.elemBytes) with
    | some bs => applyWideCopyBytes w isTwo ivs m0 rest (m.storeBytes (s.dstPtr w isTwo ivs) bs)
    | none => applyWideCopyBytes w isTwo ivs m0 rest m

@[expose] public def CopyStep2Ok (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) (streams : List ConcCopyStream) : Prop :=
  ∀ s ∈ streams,
    (m0.loadBytes (s.srcPtr w isTwo ivs) (2 * s.elemBytes)).isSome = true ∧
    ∀ j < 2 * s.elemBytes, (m0.get? (s.dstPtr w isTwo ivs + BitVec.ofNat 64 j)).isSome = true

private theorem storeBytes_comm_applyCopyBytes {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {m0 : Mem 64} {a : BitVec 64} {bs : List UInt8} :
    ∀ (rest : List ConcCopyStream) (m : Mem 64),
      (∀ s ∈ rest, ∀ i < bs.length, ∀ j < s.elemBytes,
        a + BitVec.ofNat 64 i ≠ s.dstPtr w isTwo ivs + BitVec.ofNat 64 j) →
      applyCopyBytes w isTwo ivs m0 rest (m.storeBytes a bs) =
        (applyCopyBytes w isTwo ivs m0 rest m).storeBytes a bs
  | [], _, _ => rfl
  | s :: rest, m, hdisj => by
    dsimp only [applyCopyBytes]
    have hs := hdisj s (List.mem_cons_self ..)
    have hrest : ∀ s' ∈ rest, ∀ i < bs.length, ∀ j < s'.elemBytes,
        a + BitVec.ofNat 64 i ≠ s'.dstPtr w isTwo ivs + BitVec.ofNat 64 j :=
      fun s' hs' => hdisj s' (List.mem_cons_of_mem _ hs')
    cases hlb : m0.loadBytes (s.srcPtr w isTwo ivs) s.elemBytes with
    | none => exact storeBytes_comm_applyCopyBytes rest m hrest
    | some sbs =>
      dsimp only
      have hslen := loadBytes_length hlb
      rw [storeBytes_comm_disjoint m a (s.dstPtr w isTwo ivs) bs sbs
        (fun i hi j hj => hs i hi j (hslen ▸ hj))]
      exact storeBytes_comm_applyCopyBytes rest _ hrest

public theorem wideStep_eq_two_scalarSteps {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem : Nat} {m0 : Mem 64}
    {streams : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem streams) (hge : 2 ≤ rem)
    (hok : CopyStep2Ok w isTwo ivs m0 streams) :
    applyWideCopyBytes w isTwo ivs m0 streams m0 =
      applyCopyBytes w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 1)) m0 streams
        (applyCopyBytes w isTwo ivs m0 streams m0) := by
  have hgen : ∀ (rest : List ConcCopyStream) (m : Mem 64),
      CopyDisjInv w isTwo ivs rem rest →
      CopyStep2Ok w isTwo ivs m0 rest →
      applyWideCopyBytes w isTwo ivs m0 rest m =
        applyCopyBytes w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 1)) m0 rest
          (applyCopyBytes w isTwo ivs m0 rest m) := by
    intro rest
    induction rest with
    | nil => intro _ _ _; rfl
    | cons s rest ih =>
      intro m hinvR hokR
      rcases hinvR with ⟨hnw, hrem60, hst, hsd, hdd⟩
      have hsIn : s ∈ s :: rest := List.mem_cons_self ..
      have ⟨hsi, hdi, _, hdnw⟩ := hst s hsIn
      obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp (hokR s hsIn).1
      have hbs2' : m0.loadBytes (s.srcPtr w isTwo ivs) (s.elemBytes + s.elemBytes) = some bs2 := by
        simpa [Nat.two_mul] using hbs2
      rw [loadBytes_add] at hbs2'
      cases hlb0 : m0.loadBytes (s.srcPtr w isTwo ivs) s.elemBytes with
      | none => rw [hlb0] at hbs2'; cases hbs2'
      | some bs0 =>
        rw [hlb0] at hbs2'
        cases hlb1 : m0.loadBytes (s.srcPtr w isTwo ivs + BitVec.ofNat 64 s.elemBytes)
            s.elemBytes with
        | none => rw [hlb1] at hbs2'; cases hbs2'
        | some bs1 =>
          rw [hlb1] at hbs2'
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hbs2'
          have hlen0 := loadBytes_length hlb0
          have hlen1 := loadBytes_length hlb1
          have ⟨hps1, hpd1⟩ := ptr_add_step (s := s) hnw (by omega : 1 < rem) hsi hdi
          simp only [Nat.one_mul] at hps1 hpd1
          have hinvTail : CopyDisjInv w isTwo ivs rem rest :=
            ⟨hnw, hrem60, fun x hx => hst x (List.mem_cons_of_mem _ hx),
              fun x hx y hy => hsd x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy),
              fun i j hi hj hne =>
                hdd (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)⟩
          have hokTail : CopyStep2Ok w isTwo ivs m0 rest :=
            fun x hx => hokR x (List.mem_cons_of_mem _ hx)
          have hcomm : ∀ x ∈ rest, ∀ i < bs1.length, ∀ j < x.elemBytes,
              (s.dstPtr w isTwo ivs + BitVec.ofNat 64 s.elemBytes) + BitVec.ofNat 64 i ≠
                x.dstPtr w isTwo ivs + BitVec.ofNat 64 j := by
            intro x hx i hi j hj
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have ⟨_, _, _, hdnwX⟩ := hst _ (List.mem_cons_of_mem _ (List.getElem_mem hidx))
            have hdisjSX := hdd 0 (idx + 1) (by simp) (by simpa using hidx) (by omega)
            have hsubS : s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
              have := Nat.mul_le_mul_right s.elemBytes hge; omega
            have hsubX : 0 + rest[idx].elemBytes ≤ rem * rest[idx].elemBytes := by
              have := Nat.mul_le_mul_right rest[idx].elemBytes (by omega : 1 ≤ rem); omega
            simpa using interval_sub_addr_ne hdnw hdnwX hdisjSX hsubS hsubX (hlen1 ▸ hi) hj
          dsimp only [applyWideCopyBytes, applyCopyBytes]
          rw [hbs2, hlb0, hps1, hlb1, hpd1]; dsimp only
          have h2le : bs0.length + bs1.length ≤ 2 ^ 64 := by
            rw [hlen0, hlen1]; dsimp only [ConcCopyStream.elemBytes]; cases s.is64 <;> decide
          rw [← hbs2', ← storeBytes_append m (s.dstPtr w isTwo ivs) bs0 bs1 h2le,
            hlen0, ih _ hinvTail hokTail, storeBytes_comm_applyCopyBytes rest _ hcomm]
  exact hgen streams m0 hinv hok

/-! ## Section 3: Width-Parametric Symbolic Evaluation & Copy-Body Matcher Soundness -/

/-- Evaluate a loop-invariant `AddrSpec` in `vsOuter`, returning `(base, off)`. -/
@[expose] public def evalAddrSpec (vsOuter : List ((t : Ty) × Val t)) (a : AddrSpec) :
    Option (BitVec 64 × BitVec 64) := do
  let baseA ← denoteArg vsOuter a.base
  let off ← match a.off? with
    | none => some 0#64
    | some o => (denoteArg vsOuter o).map Arg.val
  some (baseA.val, off)

/-- Evaluate a `CopyStream` in `vsOuter` into a concrete `ConcCopyStream`. -/
@[expose] public def evalCopyStream (vsOuter : List ((t : Ty) × Val t)) (s : CopyStream) :
    Option ConcCopyStream := do
  let (sb, so) ← evalAddrSpec vsOuter s.src
  let (db, doff) ← evalAddrSpec vsOuter s.dst
  some { is64 := s.is64, srcBase := sb, srcOff := so, srcIvIdx := s.src.ivIdx,
         dstBase := db, dstOff := doff, dstIvIdx := s.dst.ivIdx }

/-- Evaluate a list of `CopyStream`s into `ConcCopyStream`s. -/
@[expose] public def evalCopyStreams (vsOuter : List ((t : Ty) × Val t)) :
    List CopyStream → Option (List ConcCopyStream)
  | [] => some []
  | s :: rest => do
    let cs ← evalCopyStream vsOuter s
    let cr ← evalCopyStreams vsOuter rest
    some (cs :: cr)

private theorem evalAddrSpec_isSome_of_wf {GOuter : List Ty} {vsOuter : List ((t : Ty) × Val t)}
    {nIV : Nat} {a : AddrSpec} (hCtx : CtxTypes GOuter vsOuter) (hwf : a.Wf GOuter nIV) :
    ∃ sb so, evalAddrSpec vsOuter a = some (sb, so) := by
  obtain ⟨baseA, hb⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtx hwf.1)
  cases hoff : a.off? with
  | none =>
    exact ⟨baseA.val, 0#64, by dsimp only [evalAddrSpec]; rw [hb, hoff]; rfl⟩
  | some o =>
    have hoWf : checkArg GOuter i64 o = true := by have h := hwf.2.1; rw [hoff] at h; exact h
    obtain ⟨oA, ho⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtx hoWf)
    exact ⟨baseA.val, oA.val, by dsimp only [evalAddrSpec]; rw [hb, hoff]; dsimp only; rw [ho]; rfl⟩

public theorem evalCopyStreams_isSome_of_wf {GOuter : List Ty} {vsOuter : List ((t : Ty) × Val t)}
    {nIV : Nat} (hCtx : CtxTypes GOuter vsOuter) :
    ∀ {streams : List CopyStream}, (∀ s ∈ streams, s.Wf GOuter nIV) →
      ∃ csts, evalCopyStreams vsOuter streams = some csts
  | [], _ => ⟨[], rfl⟩
  | s :: rest, hwf => by
    have hs := hwf s (List.mem_cons_self ..)
    obtain ⟨sb, so, hsrc⟩ := evalAddrSpec_isSome_of_wf hCtx hs.1
    obtain ⟨db, doff, hdst⟩ := evalAddrSpec_isSome_of_wf hCtx hs.2
    obtain ⟨cr, hcr⟩ := evalCopyStreams_isSome_of_wf hCtx
      (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    exact ⟨{ is64 := s.is64, srcBase := sb, srcOff := so, srcIvIdx := s.src.ivIdx,
             dstBase := db, dstOff := doff, dstIvIdx := s.dst.ivIdx } :: cr,
      by
        dsimp only [evalCopyStreams, evalCopyStream]; rw [hsrc, hdst]
        dsimp only [Bind.bind, Option.bind]; rw [hcr]⟩

/-- Memory `m1` agrees with `m0` outside all byte ranges `(d, n) ∈ dsts`. -/
@[expose] public def MemAgreesOutside (dsts : List (BitVec 64 × Nat)) (m0 m1 : Mem 64) : Prop :=
  ∀ q : BitVec 64, (∀ p ∈ dsts, ∀ j < p.2, q ≠ p.1 + BitVec.ofNat 64 j) → m1.get? q = m0.get? q

/-- Byte range `[a, a + n)` is disjoint from every range in `dsts`. -/
@[expose] public def RangeDisjFrom (dsts : List (BitVec 64 × Nat)) (a : BitVec 64) (n : Nat) :
    Prop :=
  ∀ p ∈ dsts, ∀ i < n, ∀ j < p.2, a + BitVec.ofNat 64 i ≠ p.1 + BitVec.ofNat 64 j

public theorem loadBytes_eq_of_agreesOutside {dsts : List (BitVec 64 × Nat)} {m0 m1 : Mem 64}
    {a : BitVec 64} {n : Nat}
    (hagr : MemAgreesOutside dsts m0 m1) (hdisj : RangeDisjFrom dsts a n) :
    m1.loadBytes a n = m0.loadBytes a n :=
  loadBytes_congr fun i hi => hagr _ (fun p hp j hj => hdisj p hp i hi j hj)

public theorem memAgreesOutside_storeBytes {dsts : List (BitVec 64 × Nat)} {m0 m1 : Mem 64}
    {a : BitVec 64} {bs : List UInt8}
    (hagr : MemAgreesOutside dsts m0 m1) (hin : (a, bs.length) ∈ dsts) :
    MemAgreesOutside dsts m0 (m1.storeBytes a bs) := by
  intro q hq
  rw [storeBytes_get?_of_not_mem m1 a bs q (fun j hj => hq (a, bs.length) hin j hj)]
  exact hagr q hq

/-- Width-parametric semantic meaning of `SymCopy` relative to `vsOuter`, `ivs`, `m0`, `dsts`. -/
private def SymValOk (vsOuter : List ((t : Ty) × Val t)) (is32 isTwo : Bool)
    (ivs : Tup Val (ivSig (ivW is32) isTwo))
    (m0 : Mem 64) (dsts : List (BitVec 64 × Nat)) : SymCopy → ((t : Ty) × Val t) → Prop
  | .iv k, v => v = ⟨.bits (ivW is32), ivTupVal (ivW is32) isTwo ivs k⟩
  | .ivZext k, v => is32 = true ∧ v = ⟨i64, ivTupVal64 (ivW is32) isTwo ivs k⟩
  | .outer w idx0, v =>
    ∃ x : BitVec w, lookupV vsOuter (.bits w) idx0 = some x ∧ v = ⟨.bits w, x⟩
  | .const w c, v => v = ⟨.bits w, c⟩
  | .add w a b, v =>
    ∃ va vb : BitVec w,
      SymValOk vsOuter is32 isTwo ivs m0 dsts a ⟨.bits w, va⟩ ∧
      SymValOk vsOuter is32 isTwo ivs m0 dsts b ⟨.bits w, vb⟩ ∧
      v = ⟨.bits w, va + vb⟩
  | .shlConst64 a s, v =>
    ∃ va : BitVec 64, SymValOk vsOuter is32 isTwo ivs m0 dsts a ⟨i64, va⟩ ∧ v = ⟨i64, va <<< s⟩
  | .cmpU w isLt k bnd, v =>
    ∃ (bA : Arg Val (.bits w)), w = ivW is32 ∧ denoteArg vsOuter bnd = some bA ∧
      let ivVal : BitVec w := (ivTupVal64 (ivW is32) isTwo ivs k).setWidth w
      v = ⟨.bool, if isLt then decide (ivVal < bA.val) else decide (ivVal ≤ bA.val)⟩
  | .loaded is64 addr, v =>
    ∃ (sb so : BitVec 64) (val : Val (if is64 then i64 else i32)),
      evalAddrSpec vsOuter addr = some (sb, so) ∧
      v = ⟨if is64 then i64 else i32, val⟩ ∧
      let ptr := sb + ((ivTupVal64 (ivW is32) isTwo ivs addr.ivIdx + so) <<<
        (if is64 then 3 else 2))
      let eb := if is64 then 8 else 4
      RangeDisjFrom dsts ptr eb →
        ∃ bs, m0.loadBytes ptr eb = some bs ∧ bs.length = eb ∧
          ∀ m' dst, storeMem m' (if is64 then i64 else i32) dst val = m'.storeBytes dst bs
  | .other, _ => True

public def SymEnvMatch (vsOuter : List ((t : Ty) × Val t)) (is32 isTwo : Bool)
    (ivs : Tup Val (ivSig (ivW is32) isTwo))
    (m0 : Mem 64) (dsts : List (BitVec 64 × Nat))
    (vsLocal : List ((t : Ty) × Val t)) (env : Array SymCopy) : Prop :=
  env.size = vsLocal.length ∧
  ∀ idx (h : idx < vsLocal.length),
    SymValOk vsOuter is32 isTwo ivs m0 dsts env[env.size - 1 - idx]! vsLocal[idx]

public theorem symEnvMatch_empty {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)} :
    SymEnvMatch vsOuter is32 isTwo ivs m0 dsts [] #[] :=
  ⟨rfl, fun _ h => by cases h⟩

private theorem symEnvMatch_push1 {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {t : Ty} {v : Val t} {s : SymCopy}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨t, v⟩) :
    SymEnvMatch vsOuter is32 isTwo ivs m0 dsts (⟨t, v⟩ :: vsLocal) (env.push s) := by
  refine ⟨by simp [hm.1], fun idx h => ?_⟩
  cases idx with
  | zero =>
    simp only [Array.size_push, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
    rw [Array.push_eq_append, array_getElem!_push_last]; exact hs
  | succ j =>
    simp only [Array.size_push, List.getElem_cons_succ]
    have hj : j < vsLocal.length := Nat.lt_of_succ_lt_succ h
    have hsz := hm.1
    have hlt : env.size - 1 - j < env.size := by omega
    rw [show env.size + 1 - 1 - (j + 1) = env.size - 1 - j by omega,
      Array.push_eq_append, array_getElem!_append_left env #[s] _ hlt]
    exact hm.2 j hj

private theorem getElem_pushTup_right {α : Type} {f : α → Type} :
    ∀ {ts : List α} (res : Tup f ts) (acc : List ((x : α) × f x)) (idx : Nat)
      (h1 : ts.length ≤ idx) (h2 : idx < (pushTup res acc).length),
      (pushTup res acc)[idx]'h2 = acc[idx - ts.length]'(by rw [pushTup_length] at h2; omega)
  | [], (), acc, idx, _, _ => by simp [pushTup]
  | t :: ts', (v, vs), acc, idx, h1, h2 => by
    have hge : ts'.length ≤ idx := by simp at h1; omega
    have hrec := getElem_pushTup_right vs (⟨t, v⟩ :: acc) idx hge h2
    have hk : idx - ts'.length = (idx - (t :: ts').length) + 1 := by simp at h1 ⊢; omega
    dsimp only [pushTup]; rw [hrec]; simp [hk]

private theorem symEnvMatch_push_other {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {ts : List Ty} (res : Tup Val ts) :
    SymEnvMatch vsOuter is32 isTwo ivs m0 dsts (pushTup res vsLocal)
      (env ++ (ts.map fun _ => SymCopy.other).toArray) := by
  have hsz := hm.1
  have hlenOther : (ts.map fun _ => SymCopy.other).toArray.size = ts.length := by
    rw [List.size_toArray, List.length_map]
  refine ⟨by rw [Array.size_append, hlenOther, pushTup_length]; omega, fun idx h => ?_⟩
  rw [Array.size_append, hlenOther]
  have hlen : (pushTup res vsLocal).length = vsLocal.length + ts.length :=
    pushTup_length res vsLocal
  by_cases hlt : idx < ts.length
  · rw [array_getElem!_append_right env _ _ (by omega) (by omega)]
    have hlt2 : env.size + ts.length - 1 - idx - env.size <
        (ts.map fun _ => SymCopy.other).toArray.size := by rw [hlenOther]; omega
    rw [getElem!_pos (ts.map fun _ => SymCopy.other).toArray _ hlt2,
      List.getElem_toArray, List.getElem_map]; trivial
  · rw [array_getElem!_append_left env _ _ (by omega),
      show env.size + ts.length - 1 - idx = env.size - 1 - (idx - ts.length) by omega,
      getElem_pushTup_right res vsLocal idx (by omega) h]
    exact hm.2 (idx - ts.length) (by omega)

private theorem lookupV_pushTup_ivSig {vsOuter : List ((t : Ty) × Val t)}
    {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {t : Ty} {idx : Nat} {x : Val t}
    (hlt : idx < numIVs isTwo)
    (hl : lookupV (pushTup ivs vsOuter) t idx = some x) :
    (⟨t, x⟩ : (u : Ty) × Val u) = ⟨.bits w, ivTupVal w isTwo ivs (numIVs isTwo - 1 - idx)⟩ := by
  cases isTwo with
  | false =>
    rcases ivs with ⟨v0, ⟨⟩⟩
    have h0 : idx = 0 := by dsimp [numIVs] at hlt; omega
    subst h0; dsimp only [pushTup, lookupV, listGet?] at hl
    exact (castTy_some_eq hl).symm
  | true =>
    rcases ivs with ⟨v0, v1, ⟨⟩⟩
    cases idx with
    | zero => dsimp only [pushTup, lookupV, listGet?] at hl; exact (castTy_some_eq hl).symm
    | succ j =>
      have hj : j = 0 := by dsimp [numIVs] at hlt; omega
      subst hj; dsimp only [pushTup, lookupV, listGet?] at hl; exact (castTy_some_eq hl).symm

private theorem argToSym_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {t : Ty} (a : Arg K t) {va : Arg Val t}
    (hda : denoteArg (vsLocal ++ pushTup ivs vsOuter) a = some va) :
    SymValOk vsOuter is32 isTwo ivs m0 dsts (argToSym is32 (numIVs isTwo) env a) ⟨t, va.val⟩ := by
  cases a with
  | imm v =>
    dsimp only [denoteArg] at hda; cases hda
    cases t <;> first | rfl | trivial
  | var idx =>
    dsimp only [K] at idx
    dsimp only [denoteArg] at hda
    cases hl : lookupV (vsLocal ++ pushTup ivs vsOuter) t idx with
    | none => rw [hl] at hda; cases hda
    | some x =>
      rw [hl] at hda; cases hda
      dsimp only [argToSym]
      by_cases hlt : idx < env.size
      · rw [ite_eq_left hlt]
        have hltL : idx < vsLocal.length := by have := hm.1; omega
        have hget : lookupV (vsLocal ++ pushTup ivs vsOuter) t idx =
            castTy vsLocal[idx].1 t vsLocal[idx].2 := by
          dsimp only [lookupV]
          rw [listGet?_eq_getElem?, List.getElem?_append_left hltL, List.getElem?_eq_getElem hltL]
        rw [hget] at hl
        have hsig : (⟨t, x⟩ : (u : Ty) × Val u) = vsLocal[idx] := by
          cases hpair : vsLocal[idx] with
          | mk ty val => rw [hpair] at hl; exact (castTy_some_eq hl).symm
        dsimp only [Arg.val]; rw [hsig]; exact hm.2 idx hltL
      · rw [ite_eq_right hlt]
        by_cases hlt2 : idx < env.size + numIVs isTwo
        · rw [ite_eq_left hlt2]
          have hgeL : vsLocal.length ≤ idx := by have := hm.1; omega
          have hl' : lookupV (pushTup ivs vsOuter) t (idx - vsLocal.length) = some x :=
            (lookupV_append_drop vsLocal (pushTup ivs vsOuter) t idx hgeL).symm.trans hl
          have hsigIV := lookupV_pushTup_ivSig (by have := hm.1; omega) hl'
          by_cases hcond : (t == .bits (ivW is32)) = true
          · rw [ite_eq_left hcond]; dsimp only [SymValOk]
            rw [show env.size + numIVs isTwo - 1 - idx =
              numIVs isTwo - 1 - (idx - vsLocal.length) by have := hm.1; omega]
            exact hsigIV
          · rw [ite_eq_right hcond]; trivial
        · rw [ite_eq_right hlt2]
          have hlOuter : lookupV vsOuter t (idx - (env.size + numIVs isTwo)) = some x := by
            have hgeL : vsLocal.length ≤ idx := by have := hm.1; omega
            have h1 := lookupV_append_drop vsLocal (pushTup ivs vsOuter) t idx hgeL
            have hlenIV : (pushTup ivs []).length = numIVs isTwo := by
              rw [pushTup_length]; cases isTwo <;> rfl
            have h2 := lookupV_append_drop (pushTup ivs []) vsOuter t (idx - vsLocal.length)
              (by have := hm.1; omega)
            rw [← pushTup_eq_append, show idx - vsLocal.length - (pushTup ivs []).length =
              idx - (env.size + numIVs isTwo) by have := hm.1; omega] at h2
            exact h2.symm.trans (h1.symm.trans hl)
          by_cases ht64 : (t == i64) = true
          · rw [ite_eq_left ht64]; obtain rfl := beq_iff_eq.mp ht64; exact ⟨x, hlOuter, rfl⟩
          · rw [ite_eq_right ht64]
            by_cases ht32 : (t == i32) = true
            · rw [ite_eq_left ht32]; obtain rfl := beq_iff_eq.mp ht32; exact ⟨x, hlOuter, rfl⟩
            · rw [ite_eq_right ht32]; trivial

private theorem ivTupVal64_setWidth (is32 isTwo : Bool)
    (ivs : Tup Val (ivSig (ivW is32) isTwo)) (k : Nat) :
    (ivTupVal64 (ivW is32) isTwo ivs k).setWidth (ivW is32) =
      ivTupVal (ivW is32) isTwo ivs k := by
  cases is32
  · exact BitVec.setWidth_eq _
  · dsimp only [ivW, ivTupVal64]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

public theorem argToSym_cmpU_wp {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {c : Arg K .bool} {vc : Arg Val .bool}
    (hdc : denoteArg (vsLocal ++ pushTup ivs vsOuter) c = some vc)
    {isLt : Bool} {ivIdx : Nat} {bnd : Arg K (.bits (ivW is32))}
    {bndA : Arg Val (.bits (ivW is32))}
    (hs : argToSym is32 (numIVs isTwo) env c = .cmpU (ivW is32) isLt ivIdx bnd)
    (hbnd : denoteArg vsOuter bnd = some bndA) :
    vc.val = if isLt then decide (ivTupVal (ivW is32) isTwo ivs ivIdx < bndA.val)
      else decide (ivTupVal (ivW is32) isTwo ivs ivIdx ≤ bndA.val) := by
  have hok := argToSym_correct hm c hdc; rw [hs] at hok
  rcases hok with ⟨bA', _, hbA', hvEq⟩; rw [hbnd] at hbA'; cases hbA'
  have hv := sigma_val_eq hvEq
  change vc.val = (if isLt then
    decide ((ivTupVal64 (ivW is32) isTwo ivs ivIdx).setWidth (ivW is32) < bndA.val)
    else decide ((ivTupVal64 (ivW is32) isTwo ivs ivIdx).setWidth (ivW is32) ≤ bndA.val)) at hv
  rw [hv, ivTupVal64_setWidth]

private theorem symToOuter_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {w : Nat} {s : SymCopy} {v : BitVec w} {a : Arg K (.bits w)}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨.bits w, v⟩)
    (hm : symToOuter w s = some a) :
    ∃ va : Arg Val (.bits w), denoteArg vsOuter a = some va ∧ va.val = v := by
  cases s with
  | outer w' idx0 =>
    dsimp only [symToOuter] at hm
    by_cases hw : (w' == w) = true
    · rw [ite_eq_left hw] at hm; obtain rfl := beq_iff_eq.mp hw; cases hm
      rcases hs with ⟨x, hl, heq⟩
      have hx := sigma_val_eq heq; subst hx
      exact ⟨.var v, by simp [denoteArg, hl], rfl⟩
    · rw [ite_eq_right hw] at hm; cases hm
  | const w' c =>
    dsimp only [symToOuter] at hm
    by_cases hw : w' = w
    · subst hw; rw [dite_eq_left rfl] at hm; cases hm
      have hc := sigma_val_eq hs; subst hc
      exact ⟨.imm v, rfl, rfl⟩
    · rw [dite_eq_right hw] at hm; cases hm
  | _ => dsimp only [symToOuter] at hm; cases hm

private theorem denoteArgs_singleton_some {V : Ty → Type}
    {vs : List ((t : Ty) × V t)} {t : Ty} {a : Arg K t} {va : Arg V t}
    (h : denoteArgs vs (ts := [t]) (a, ()) = some (va, ())) : denoteArg vs a = some va := by
  rw [denoteArgs_singleton_eq] at h
  cases hd : denoteArg vs a <;> simp_all

private theorem denoteArgs_pair_some {V : Ty → Type}
    {vs : List ((t : Ty) × V t)} {t₁ t₂ : Ty} {a : Arg K t₁} {b : Arg K t₂}
    {va : Arg V t₁} {vb : Arg V t₂}
    (h : denoteArgs vs (ts := [t₁, t₂]) (a, b, ()) = some (va, vb, ())) :
    denoteArg vs a = some va ∧ denoteArg vs b = some vb := by
  rw [denoteArgs_pair_eq] at h
  cases hda : denoteArg vs a <;> cases hdb : denoteArg vs b <;> simp_all

private theorem evalSymCmp_wp {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {o : CmpOp} {sa sb : SymCopy} {va vb : BitVec (ivW is32)}
    (ha : SymValOk vsOuter is32 isTwo ivs m0 dsts sa ⟨.bits (ivW is32), va⟩)
    (hb : SymValOk vsOuter is32 isTwo ivs m0 dsts sb ⟨.bits (ivW is32), vb⟩) :
    SymValOk vsOuter is32 isTwo ivs m0 dsts (evalSymCmp (ivW is32) o sa sb)
      ⟨.bool, o.evalBits va vb⟩ := by
  have hmk (isLt : Bool) {k : Nat} {bnd : Arg K (.bits (ivW is32))}
      {bA : Arg Val (.bits (ivW is32))} {vx vy : BitVec (ivW is32)}
      (hx : vx = ivTupVal (ivW is32) isTwo ivs k) (hy : vy = bA.val)
      (hdb : denoteArg vsOuter bnd = some bA) :
      SymValOk vsOuter is32 isTwo ivs m0 dsts (.cmpU (ivW is32) isLt k bnd)
        ⟨.bool, if isLt then vx.ult vy else vx.ule vy⟩ := by
    refine ⟨bA, rfl, hdb, ?_⟩
    change (⟨Ty.bool, if isLt then vx.ult vy else vx.ule vy⟩ : (t : Ty) × Val t) =
      ⟨Ty.bool, if isLt then
        decide ((ivTupVal64 (ivW is32) isTwo ivs k).setWidth (ivW is32) < bA.val)
        else decide ((ivTupVal64 (ivW is32) isTwo ivs k).setWidth (ivW is32) ≤ bA.val)⟩
    rw [ivTupVal64_setWidth, hx, hy]
    cases isLt <;> simp [BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def]
  dsimp only [evalSymCmp]
  cases o with
  | ult | ule =>
    cases sa with
    | iv k =>
      cases hso : symToOuter (ivW is32) sb with
      | none => trivial
      | some bnd =>
        obtain ⟨bA, hdb, hvb⟩ := symToOuter_correct hb hso
        first
        | exact hmk true (sigma_val_eq ha) hvb.symm hdb
        | exact hmk false (sigma_val_eq ha) hvb.symm hdb
    | _ => trivial
  | ugt | uge =>
    cases sb with
    | iv k =>
      cases hso : symToOuter (ivW is32) sa with
      | none => trivial
      | some bnd =>
        obtain ⟨bA, hdb, hva⟩ := symToOuter_correct ha hso
        first
        | exact hmk true (sigma_val_eq hb) hva.symm hdb
        | exact hmk false (sigma_val_eq hb) hva.symm hdb
    | _ => trivial
  | _ => trivial

public theorem evalSymOp_wp {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {ts : List Ty} (op : Op K ts) {valArgs : Tup (Arg Val) op.sig}
    (hargs : denoteArgs (vsLocal ++ pushTup ivs vsOuter) op.args = some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      SymEnvMatch vsOuter is32 isTwo ivs m0 dsts (pushTup res vsLocal)
        (env ++ (evalSymOp is32 (numIVs isTwo) env op).toArray) := by
  have hNone {ts' : List Ty} {op' : Op K ts'} {va' : Tup (Arg Val) op'.sig}
      {P' : Tup Val ts' → Prop} (hw' : op'.code.wp (vals va') P')
      (h1 : evalSymOp1 is32 (numIVs isTwo) env op' = none) :
      ∃ res : Tup Val ts', P' res ∧
        SymEnvMatch vsOuter is32 isTwo ivs m0 dsts (pushTup res vsLocal)
          (env ++ (evalSymOp is32 (numIVs isTwo) env op').toArray) := by
    obtain ⟨res, hres⟩ := OpCode.wp_exists _ _ hw'
    have heq : evalSymOp is32 (numIVs isTwo) env op' = ts'.map fun _ => .other := by
      dsimp only [evalSymOp]; rw [h1]; cases ts' with | nil => rfl | cons _ tl => cases tl <;> rfl
    exact ⟨res, hres, heq ▸ symEnvMatch_push_other hm res⟩
  rcases op with ⟨code, args⟩; dsimp only at valArgs hargs hwp
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases ht : (t == i64 || t == i32) = true
    · rw [OpCode.wp_copy] at hwp; dsimp only [vals] at hwp
      refine ⟨(va.val, ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1, pushTup]; rw [ite_eq_left ht]
      exact symEnvMatch_push1 hm (argToSym_correct hm a hda)
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [ite_eq_right ht])
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases hc : (m == 32 && n == 64 && is32) = true
    · have ⟨⟨hm32, hn64⟩, his32⟩ :=
        (Bool.and_eq_true_iff.mp hc).imp Bool.and_eq_true_iff.mp id
      obtain rfl := beq_iff_eq.mp hm32; obtain rfl := beq_iff_eq.mp hn64; subst his32
      cases hsa : argToSym true (numIVs isTwo) env a with
      | iv k =>
        rw [OpCode.wp_zext] at hwp; dsimp only [vals] at hwp
        have hok := argToSym_correct hm a hda; rw [hsa] at hok
        have hval : va.val = ivTupVal 32 isTwo ivs k := sigma_val_eq hok
        refine ⟨(va.val.setWidth 64, ()), hwp, ?_⟩
        dsimp only [evalSymOp, evalSymOp1, pushTup]; rw [ite_eq_left hc, hsa]
        exact symEnvMatch_push1 hm ⟨rfl, by rw [hval]; rfl⟩
      | _ => exact hNone hwp (by dsimp only [evalSymOp1]; rw [ite_eq_left hc, hsa])
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [ite_eq_right hc])
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    have ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    cases t with
    | bits w =>
      by_cases hw : (w == 32 || w == 64) = true
      · rw [OpCode.wp_add] at hwp; dsimp only [vals, lift2] at hwp
        refine ⟨(va.val + vb.val, ()), hwp, ?_⟩
        dsimp only [evalSymOp, evalSymOp1, pushTup]; rw [ite_eq_left hw]
        exact symEnvMatch_push1 hm
          ⟨va.val, vb.val, argToSym_correct hm a hda, argToSym_correct hm b hdb, rfl⟩
      · exact hNone hwp (by dsimp only [evalSymOp1]; rw [ite_eq_right hw])
    | _ => exact hNone hwp rfl
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    have ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht : (t == i64) = true
    · obtain rfl := beq_iff_eq.mp ht
      rw [OpCode.wp_shl] at hwp; dsimp only [vals, lift2] at hwp
      refine ⟨(va.val <<< (vb.val.toNat % 64), ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1, pushTup]; rw [ite_eq_left ht]
      change SymEnvMatch vsOuter is32 isTwo ivs m0 dsts
        (⟨i64, va.val <<< (vb.val.toNat % 64)⟩ :: vsLocal) (env.push _)
      cases hsb : argToSym is32 (numIVs isTwo) env b with
      | const w c =>
        dsimp only
        by_cases hw : w = 64
        · subst hw; rw [dite_eq_left rfl]
          have hokb := argToSym_correct hm b hdb; rw [hsb] at hokb
          have hvc := sigma_val_eq hokb; subst hvc
          exact symEnvMatch_push1 hm ⟨va.val, argToSym_correct hm a hda, rfl⟩
        · rw [dite_eq_right hw]; exact symEnvMatch_push1 hm trivial
      | _ => exact symEnvMatch_push1 hm trivial
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [ite_eq_right ht])
  | cmp o t mk hmk =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    have ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht : (t == .bits (ivW is32)) = true
    · obtain rfl := beq_iff_eq.mp ht; subst hmk
      rw [OpCode.wp_cmp _ _ rfl, cast_eq] at hwp; dsimp only [vals, liftCmp] at hwp
      refine ⟨(o.evalBits va.val vb.val, ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1, pushTup]; rw [ite_eq_left ht]
      exact symEnvMatch_push1 hm
        (evalSymCmp_wp (argToSym_correct hm a hda) (argToSym_correct hm b hdb))
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [ite_eq_right ht])
  | _ => exact hNone hwp rfl

private theorem matchLoopIdx64_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 64} {k : Nat}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i64, v⟩)
    (hm : matchLoopIdx64 is32 s = some k) :
    v = ivTupVal64 (ivW is32) isTwo ivs k := by
  cases s with
  | ivZext j =>
    dsimp only [matchLoopIdx64] at hm
    cases is32 <;> simp at hm; subst hm; exact sigma_val_eq hs.2
  | iv j =>
    dsimp only [matchLoopIdx64] at hm
    cases is32 <;> simp at hm; subst hm
    simpa [ivW, ivTupVal64, BitVec.setWidth_eq] using sigma_val_eq hs
  | _ => dsimp only [matchLoopIdx64] at hm; cases hm

private theorem matchOffLoop_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 64} {k : Nat} {off? : Option (Arg K i64)}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i64, v⟩)
    (hm : matchOffLoop is32 s = some (k, off?)) :
    ∃ off : BitVec 64,
      (match off? with | none => some 0#64 | some o => (denoteArg vsOuter o).map Arg.val) =
        some off ∧
      v = ivTupVal64 (ivW is32) isTwo ivs k + off := by
  cases s with
  | add w a b =>
    dsimp only [matchOffLoop] at hm
    by_cases hw : (w == 64) = true
    · rw [ite_eq_left hw] at hm; obtain rfl := beq_iff_eq.mp hw
      rcases hs with ⟨va, vb, ha, hb, heq⟩
      obtain rfl := sigma_val_eq heq
      cases hma : matchLoopIdx64 is32 a with
      | some ka =>
        rw [hma] at hm
        rcases Option.map_eq_some_iff.mp hm with ⟨o, ho, heq2⟩; cases heq2
        obtain ⟨oA, hdo, hvo⟩ := symToOuter_correct hb ho
        exact ⟨oA.val, by simp [hdo], by rw [matchLoopIdx64_correct ha hma, hvo]⟩
      | none =>
        rw [hma] at hm
        cases hmb : matchLoopIdx64 is32 b with
        | some kb =>
          rw [hmb] at hm
          rcases Option.map_eq_some_iff.mp hm with ⟨o, ho, heq2⟩; cases heq2
          obtain ⟨oA, hdo, hvo⟩ := symToOuter_correct ha ho
          exact ⟨oA.val, by simp [hdo],
            by rw [matchLoopIdx64_correct hb hmb, hvo, BitVec.add_comm]⟩
        | none => rw [hmb] at hm; cases hm
    · rw [ite_eq_right hw] at hm; cases hm
  | _ =>
    dsimp only [matchOffLoop] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq2⟩; cases heq2
    exact ⟨0#64, rfl, by rw [matchLoopIdx64_correct hs hk', BitVec.add_zero]⟩

private theorem matchAddr_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 64} {sh : Nat} {addr : AddrSpec}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i64, v⟩)
    (hm : matchAddr is32 sh s = some addr) :
    ∃ sb so : BitVec 64, evalAddrSpec vsOuter addr = some (sb, so) ∧
      v = sb + ((ivTupVal64 (ivW is32) isTwo ivs addr.ivIdx + so) <<< sh) := by
  cases s with
  | add w x y =>
    dsimp only [matchAddr] at hm
    by_cases hw : (w == 64) = true
    · rw [ite_eq_left hw] at hm; obtain rfl := beq_iff_eq.mp hw
      rcases hs with ⟨vx, vy, hx, hy, heq⟩
      obtain rfl := sigma_val_eq heq
      let check (p idx : SymCopy) : Option AddrSpec :=
        match symToOuter 64 p, idx with
        | some base, .shlConst64 inner sc =>
          if sc == sh then
            (matchOffLoop is32 inner).map fun (ivIdx, off?) => { base, off?, ivIdx }
          else none
        | _, _ => none
      have hchk : ∀ (p idx : SymCopy) (vp vi : BitVec 64),
          SymValOk vsOuter is32 isTwo ivs m0 dsts p ⟨i64, vp⟩ →
          SymValOk vsOuter is32 isTwo ivs m0 dsts idx ⟨i64, vi⟩ →
          check p idx = some addr →
          ∃ sb so : BitVec 64, evalAddrSpec vsOuter addr = some (sb, so) ∧
            vp + vi = sb + ((ivTupVal64 (ivW is32) isTwo ivs addr.ivIdx + so) <<< sh) := by
        intro p idx vp vi hp hi hc
        dsimp only [check] at hc
        cases hp' : symToOuter 64 p with
        | none => rw [hp'] at hc; cases hc
        | some base =>
          rw [hp'] at hc
          cases idx with
          | shlConst64 inner sc =>
            dsimp only at hc
            by_cases hsc : (sc == sh) = true
            · rw [ite_eq_left hsc] at hc; obtain rfl := beq_iff_eq.mp hsc
              rcases Option.map_eq_some_iff.mp hc with ⟨⟨ivIdx, off?⟩, hmo, rfl⟩
              obtain ⟨bA, hdb, hvb⟩ := symToOuter_correct hp hp'
              rcases hi with ⟨vin, hin, hvi⟩; obtain rfl := sigma_val_eq hvi
              obtain ⟨so, hso, hvin⟩ := matchOffLoop_correct hin hmo
              refine ⟨bA.val, so, ?_, by rw [hvb, hvin]⟩
              cases off? with
              | none =>
                dsimp only at hso; injection hso with hso; subst hso
                dsimp only [evalAddrSpec]; rw [hdb]; rfl
              | some o =>
                dsimp only [evalAddrSpec] at hso ⊢; rw [hdb]
                dsimp only [Bind.bind, Option.bind]; rw [hso]
            · rw [ite_eq_right hsc] at hc; cases hc
          | _ => cases hc
      change (match check x y with | some r => some r | none => check y x) = some addr at hm
      cases hxy : check x y with
      | some r => rw [hxy] at hm; cases hm; exact hchk x y vx vy hx hy hxy
      | none => rw [hxy] at hm; rw [BitVec.add_comm]; exact hchk y x vy vx hy hx hm
    · rw [ite_eq_right hw] at hm; cases hm
  | _ => dsimp only [matchAddr] at hm; cases hm

private theorem isSymIv_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {k : Nat} {s : SymCopy} {v : BitVec (ivW is32)}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨.bits (ivW is32), v⟩)
    (h : isSymIv k s = true) : v = ivTupVal (ivW is32) isTwo ivs k := by
  cases s with
  | iv j => dsimp only [isSymIv] at h; obtain rfl := beq_iff_eq.mp h; exact sigma_val_eq hs
  | _ => cases h

private theorem isSymConst1_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {w : Nat} {s : SymCopy} {v : BitVec w}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨.bits w, v⟩)
    (h : isSymConst1 w s = true) : v = BitVec.ofNat w 1 := by
  cases s with
  | const w' c =>
    dsimp only [isSymConst1] at h
    by_cases hw : w' = w
    · subst hw; rw [dite_eq_left rfl] at h
      obtain rfl := beq_iff_eq.mp h; exact sigma_val_eq hs
    · rw [dite_eq_right hw] at h; cases h
  | _ => cases h

private theorem matchInc1_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {k : Nat} {s : SymCopy} {v : BitVec (ivW is32)}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨.bits (ivW is32), v⟩)
    (hm : matchInc1 is32 k s = true) :
    v = ivTupVal (ivW is32) isTwo ivs k + BitVec.ofNat (ivW is32) 1 := by
  cases s with
  | add w a b =>
    dsimp only [matchInc1] at hm
    rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
    rcases hm with ⟨rfl, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · rcases hs with ⟨va, vb, hsa, hsb, heq⟩; obtain rfl := sigma_val_eq heq
      rw [isSymIv_correct hsa ha, isSymConst1_correct hsb hb]
    · rcases hs with ⟨va, vb, hsa, hsb, heq⟩; obtain rfl := sigma_val_eq heq
      rw [isSymConst1_correct hsa ha, isSymIv_correct hsb hb, BitVec.add_comm]
  | _ => cases hm

private theorem checkJump0Inc_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {ts : List Ty} (args : Tup (Arg K) ts) (vargs : Tup (Arg Val) ts)
    (hda : denoteArgs (vsLocal ++ pushTup ivs vsOuter) args = some vargs)
    (hinc : checkJump0Inc is32 isTwo env args = true) :
    ∃ hts : ts = ivSig (ivW is32) isTwo,
      hts ▸ vals vargs = ivTupAdd (ivW is32) isTwo ivs (BitVec.ofNat (ivW is32) 1) := by
  dsimp only [checkJump0Inc] at hinc
  cases hc : castListTy ts (ivSig (ivW is32) isTwo) args with
  | none => rw [hc] at hinc; cases hinc
  | some ivArgs =>
    rw [hc] at hinc
    obtain ⟨rfl, rfl⟩ := castListTy_eq_some hc
    refine ⟨rfl, ?_⟩
    cases isTwo with
    | false =>
      dsimp only [ivSig] at args vargs hda ⊢
      rcases args with ⟨a0, ⟨⟩⟩; rcases vargs with ⟨va0, ⟨⟩⟩; rcases ivs with ⟨v0, ⟨⟩⟩
      have h0 := matchInc1_correct (argToSym_correct hm a0 (denoteArgs_singleton_some hda)) hinc
      dsimp only [ivTupVal] at h0
      change (va0.val, ()) = (v0 + 1#(ivW is32), ()); rw [h0]
    | true =>
      dsimp only [ivSig] at args vargs hda ⊢
      rcases args with ⟨a0, a1, ⟨⟩⟩; rcases vargs with ⟨va0, va1, ⟨⟩⟩; rcases ivs with ⟨v0, v1, ⟨⟩⟩
      rw [Bool.and_eq_true] at hinc
      have ⟨hda0, hda1⟩ := denoteArgs_pair_some hda
      have h0 := matchInc1_correct (argToSym_correct hm a0 hda0) hinc.1
      have h1 := matchInc1_correct (argToSym_correct hm a1 hda1) hinc.2
      dsimp only [ivTupVal] at h0 h1
      change (va0.val, va1.val, ()) = (v0 + 1#(ivW is32), v1 + 1#(ivW is32), ())
      simp [h0, h1]

/-- Concrete destination byte intervals for a list of streams at `ivs`. -/
@[expose] public def stepDstRanges (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (csts : List ConcCopyStream) : List (BitVec 64 × Nat) :=
  csts.map fun s => (s.dstPtr w isTwo ivs, s.elemBytes)

private theorem applyCopyBytes_append (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) (xs ys : List ConcCopyStream) (m : Mem 64) :
    applyCopyBytes w isTwo ivs m0 (xs ++ ys) m =
      applyCopyBytes w isTwo ivs m0 ys (applyCopyBytes w isTwo ivs m0 xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons s xs ih =>
    dsimp only [List.cons_append, applyCopyBytes]
    cases m0.loadBytes (s.srcPtr w isTwo ivs) s.elemBytes <;> exact ih _

private theorem evalCopyStreams_append_inv {vsOuter : List ((t : Ty) × Val t)}
    {xs ys : List CopyStream} {cAll : List ConcCopyStream}
    (h : evalCopyStreams vsOuter (xs ++ ys) = some cAll) :
    ∃ cXs cYs, evalCopyStreams vsOuter xs = some cXs ∧
      evalCopyStreams vsOuter ys = some cYs ∧ cAll = cXs ++ cYs := by
  induction xs generalizing cAll with
  | nil => exact ⟨[], cAll, rfl, h, rfl⟩
  | cons s xs ih =>
    rw [List.cons_append] at h; dsimp only [evalCopyStreams] at h
    cases hc : evalCopyStream vsOuter s with
    | none => rw [hc] at h; cases h
    | some cs =>
      rw [hc] at h; dsimp only [Option.bind_eq_bind, Option.bind] at h
      cases hr : evalCopyStreams vsOuter (xs ++ ys) with
      | none => rw [hr] at h; cases h
      | some cr =>
        rw [hr] at h; injection h with h
        obtain ⟨cA, cR, hA, hR, hEq⟩ := ih hr
        exact ⟨cs :: cA, cR,
          by dsimp only [evalCopyStreams]; rw [hc]; dsimp only [Bind.bind, Option.bind]; rw [hA],
          hR, by rw [← h, hEq]; rfl⟩

private theorem evalCopyStreams_append_singleton {vsOuter : List ((t : Ty) × Val t)}
    {xs : List CopyStream} {cxs : List ConcCopyStream} {st : CopyStream} {cst : ConcCopyStream}
    (hxs : evalCopyStreams vsOuter xs = some cxs) (hst : evalCopyStream vsOuter st = some cst) :
    evalCopyStreams vsOuter (xs ++ [st]) = some (cxs ++ [cst]) := by
  induction xs generalizing cxs with
  | nil =>
    cases hxs; dsimp only [List.nil_append, evalCopyStreams]; rw [hst]; rfl
  | cons x xs' ih =>
    dsimp only [evalCopyStreams] at hxs
    cases hx : evalCopyStream vsOuter x with
    | none => rw [hx] at hxs; cases hxs
    | some cx =>
      rw [hx] at hxs; dsimp only [Option.bind_eq_bind, Option.bind] at hxs
      cases hr : evalCopyStreams vsOuter xs' with
      | none => rw [hr] at hxs; cases hxs
      | some cr =>
        rw [hr] at hxs; injection hxs with hxs
        subst hxs
        dsimp only [List.cons_append, evalCopyStreams]; rw [hx]
        dsimp only [Bind.bind, Option.bind]; rw [ih hr]

private theorem elemIs64?_eq_some {t : Ty} {is64 : Bool} (h : elemIs64? t = some is64) :
    t = if is64 then i64 else i32 := by
  dsimp only [elemIs64?] at h
  by_cases h32 : (t == i32) = true
  · rw [ite_eq_left h32] at h; cases h; exact beq_iff_eq.mp h32
  · rw [ite_eq_right h32] at h
    by_cases h64 : (t == i64) = true
    · rw [ite_eq_left h64] at h; cases h; exact beq_iff_eq.mp h64
    · rw [ite_eq_right h64] at h; cases h

private theorem matchCopyTail_prefix {rs : List Ty} {is32 isTwo : Bool} :
    ∀ {env : Array SymCopy} {acc : List CopyStream} {pIn : Option (BitVec 32)} {tf : TFlat rs}
      {sts : List CopyStream} {pOut : Option (BitVec 32)},
      matchCopyTail is32 isTwo env acc pIn tf = some (sts, pOut) →
      (∃ tl, sts = acc.reverse ++ tl) ∧ (pIn.isSome = true → sts = acc.reverse ∧ pOut = pIn)
  | _, _, _, .let_ op _, _, _, hm => by
    dsimp only [matchCopyTail] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; exact matchCopyTail_prefix hm
    · rw [ite_eq_right hpure] at hm; cases hm
  | env, _, pIn, .load t a _, _, _, hm => by
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      cases helem : elemIs64? t with
      | none => rw [helem] at hm; cases hm
      | some is64 =>
        rw [helem] at hm; dsimp only at hm
        cases hma : matchAddr is32 (if is64 then 3 else 2)
            (argToSym is32 (numIVs isTwo) env a) with
        | none => rw [hma] at hm; cases hm
        | some _ =>
          rw [hma] at hm
          exact ⟨(matchCopyTail_prefix hm).1, fun h => absurd h hpoi⟩
  | env, acc, pIn, .store (t := t) v a _, _, _, hm => by
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      cases h1 : argToSym is32 (numIVs isTwo) env v with
      | loaded is64 sA =>
        rw [h1] at hm; dsimp only at hm
        by_cases hlen : acc.length ≥ 4
        · simp only [hlen, ↓reduceIte] at hm; cases hm
        · simp only [hlen, ↓reduceIte] at hm
          by_cases ht : (t == if is64 then i64 else i32) = true
          · simp only [ht, ↓reduceIte] at hm
            cases h2 : matchAddr is32 (if is64 then 3 else 2)
                (argToSym is32 (numIVs isTwo) env a) with
            | none => rw [h2] at hm; cases hm
            | some dA =>
              rw [h2] at hm
              obtain ⟨tl, htl⟩ := (matchCopyTail_prefix hm).1
              exact ⟨⟨{ is64, src := sA, dst := dA } :: tl,
                by simpa [List.reverse_cons, List.append_assoc] using htl⟩,
                fun h => absurd h hpoi⟩
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | const w' c =>
        rw [h1] at hm; dsimp only at hm
        by_cases hw32 : w' = 32
        · subst hw32; rw [dite_eq_left rfl] at hm
          by_cases ht : (t == i32) = true
          · simp only [ht, ↓reduceIte] at hm
            cases acc with
            | nil => cases hm
            | cons st rest =>
              cases rest with
              | cons _ _ => cases hm
              | nil =>
                dsimp only at hm
                by_cases his : (!st.is64) = true
                · simp only [his, ↓reduceIte] at hm
                  cases h2 : matchAddr is32 2 (argToSym is32 (numIVs isTwo) env a) with
                  | none => rw [h2] at hm; cases hm
                  | some pA =>
                    rw [h2] at hm; dsimp only at hm
                    by_cases hp : (pA == st.src) = true
                    · simp only [hp, ↓reduceIte] at hm
                      have ⟨hEq, _⟩ := (matchCopyTail_prefix hm).2 rfl
                      exact ⟨⟨[], by simpa using hEq⟩, fun h => absurd h hpoi⟩
                    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
                · simp only [his, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
        · rw [dite_eq_right hw32] at hm; cases hm
      | _ => rw [h1] at hm; cases hm
  | env, acc, _, .jump j args, _, _, hm => by
    dsimp only [matchCopyTail] at hm
    by_cases hc : (j == 0 && !acc.isEmpty && checkJump0Inc is32 isTwo env args) = true
    · rw [ite_eq_left hc] at hm; cases hm
      exact ⟨⟨[], by simp⟩, fun _ => ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right hc] at hm; cases hm
  | _, _, _, .roAddr .., _, _, hm | _, _, _, .fnAddr .., _, _, hm | _, _, _, .call .., _, _, hm
  | _, _, _, .callTable .., _, _, hm | _, _, _, .callInd .., _, _, hm
  | _, _, _, .stackalloc .., _, _, hm
  | _, _, _, .jnz .., _, _, hm | _, _, _, .ret _, _, _, hm
  | _, _, _, .exit .., _, _, hm | _, _, _, .hlt, _, _, hm
  | _, _, _, .group .., _, _, hm => by cases hm

/-- Per-step scalar load/store well-definedness for all streams in `csts` at `ivs` in `m0`. -/
@[expose] public def Step1Ok (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) (csts : List ConcCopyStream) : Prop :=
  ∀ s ∈ csts,
    (m0.loadBytes (s.srcPtr w isTwo ivs) s.elemBytes).isSome = true ∧
    ∀ j < s.elemBytes, (m0.get? (s.dstPtr w isTwo ivs + BitVec.ofNat 64 j)).isSome = true

private theorem matchCopyTail_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo : Bool}
    {JLoop : Cont (ivSig (ivW is32) isTwo)}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)}
    {m0 : Mem 64} {cAll : List ConcCopyStream} {pOut : Option (BitVec 32)}
    (hAllDisj : ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges (ivW is32) isTwo ivs cAll)
      (s.srcPtr (ivW is32) isTwo ivs) s.elemBytes) :
    ∀ {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy} {acc : List CopyStream}
      {cAcc : List ConcCopyStream} {pIn : Option (BitVec 32)} {tf : TFlat rs}
      {streams : List CopyStream} {m : Mem 64},
      SymEnvMatch vsOuter is32 isTwo ivs m0 (stepDstRanges (ivW is32) isTwo ivs cAll) vsLocal env →
      evalCopyStreams vsOuter streams = some cAll →
      evalCopyStreams vsOuter acc.reverse = some cAcc →
      (∃ cTail, cAll = cAcc ++ cTail) →
      m = applyCopyPoisonBytes (ivW is32) isTwo ivs m0 cAcc pIn m0 →
      (pIn = none → MemAgreesOutside (stepDstRanges (ivW is32) isTwo ivs cAll) m0 m) →
      (∀ q, (m.get? q).isSome = (m0.get? q).isSome) →
      Step1Ok (ivW is32) isTwo ivs m0 cAcc →
      matchCopyTail is32 isTwo env acc pIn tf = some (streams, pOut) →
      wp Γ Q X (denote Val Cont tf (vsLocal ++ pushTup ivs vsOuter)
        (⟨ivSig (ivW is32) isTwo, JLoop⟩ :: lsOuter)) m →
      Step1Ok (ivW is32) isTwo ivs m0 cAll ∧
      JLoop (ivTupAdd (ivW is32) isTwo ivs (BitVec.ofNat (ivW is32) 1))
        (applyCopyPoisonBytes (ivW is32) isTwo ivs m0 cAll pOut m0)
  | vsLocal, env, _, _, _, .let_ op _, _, _, henv, hcAll, hcAcc, hpre, hmEq, hagr, hdom, hokAcc,
      hm, hwp => by
    dsimp only [matchCopyTail] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; rw [denote_let_eq] at hwp
      cases hda : denoteArgs (vsLocal ++ pushTup ivs vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [wp] at hwp
        obtain ⟨res, hres, henv'⟩ := evalSymOp_wp henv op hda hwp
        rw [pushTup_append_assoc] at hres
        exact matchCopyTail_spec hAllDisj henv' hcAll hcAcc hpre hmEq hagr hdom hokAcc hm hres
    · rw [ite_eq_right hpure] at hm; cases hm
  | vsLocal, env, _, _, pIn, .load t a _, _, _, henv, hcAll, hcAcc, hpre, hmEq, hagr, hdom,
      hokAcc, hm, hwp => by
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      have hpNone : pIn = none := by cases pIn with | none => rfl | some _ => exact absurd rfl hpoi
      subst hpNone
      cases helem : elemIs64? t with
      | none => rw [helem] at hm; cases hm
      | some is64 =>
        rw [helem] at hm; dsimp only at hm
        obtain rfl := elemIs64?_eq_some helem
        cases hma : matchAddr is32 (if is64 then 3 else 2)
            (argToSym is32 (numIVs isTwo) env a) with
        | none => rw [hma] at hm; cases hm
        | some addr =>
          rw [hma] at hm; rw [denote_load_eq] at hwp
          cases hda : denoteArg (vsLocal ++ pushTup ivs vsOuter) a with
          | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
          | some va =>
            rw [hda] at hwp; dsimp only [wp] at hwp
            obtain ⟨v, hlv, hk⟩ := hwp
            obtain ⟨sb, so, hev, hptr⟩ := matchAddr_correct (argToSym_correct henv a hda) hma
            have hnb : (if is64 then i64 else i32) ≠ .bool := by cases is64 <;> decide
            have hsz : (if is64 then i64 else i32).size =
                8 * (if is64 then i64 else i32).bytes := by cases is64 <;> decide
            obtain ⟨bs, hlb, hlen, hstEq⟩ := loadVal_nonBool_spec hnb hsz hlv
            have heb : (if is64 then i64 else i32).bytes = (if is64 then 8 else 4) := by
              cases is64 <;> rfl
            have hloaded : SymValOk vsOuter is32 isTwo ivs m0
                (stepDstRanges (ivW is32) isTwo ivs cAll)
                (.loaded is64 addr) ⟨if is64 then i64 else i32, v⟩ := by
              refine ⟨sb, so, v, hev, rfl, fun hdisj => ?_⟩
              have hlb0 : m0.loadBytes
                  (sb + ((ivTupVal64 (ivW is32) isTwo ivs addr.ivIdx + so) <<<
                    (if is64 then 3 else 2))) (if is64 then 8 else 4) = some bs := by
                rw [← loadBytes_eq_of_agreesOutside (hagr rfl) hdisj, ← hptr, ← heb]; exact hlb
              exact ⟨bs, hlb0, heb ▸ hlen, hstEq⟩
            exact matchCopyTail_spec hAllDisj (symEnvMatch_push1 henv hloaded) hcAll hcAcc hpre
              hmEq hagr hdom hokAcc hm hk
  | vsLocal, env, acc, cAcc, pIn, .store (t := t) v a _, _, m, henv, hcAll, hcAcc, hpre, hmEq,
      hagr, hdom, hokAcc, hm, hwp => by
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      have hpNone : pIn = none := by cases pIn with | none => rfl | some _ => exact absurd rfl hpoi
      subst hpNone
      have hmEq0 : m = applyCopyBytes (ivW is32) isTwo ivs m0 cAcc m0 := by
        rw [hmEq, applyCopyPoisonBytes_none]
      cases hv : argToSym is32 (numIVs isTwo) env v with
      | loaded is64 srcAddr =>
        rw [hv] at hm; dsimp only at hm
        by_cases hlen : acc.length ≥ 4
        · simp only [hlen, ↓reduceIte] at hm; cases hm
        · simp only [hlen, ↓reduceIte] at hm
          by_cases ht : (t == if is64 then i64 else i32) = true
          · simp only [ht, ↓reduceIte] at hm
            have htEq : t = (if is64 then i64 else i32) := beq_iff_eq.mp ht
            cases hma : matchAddr is32 (if is64 then 3 else 2)
                (argToSym is32 (numIVs isTwo) env a) with
            | none => rw [hma] at hm; cases hm
            | some dstAddr =>
              rw [hma] at hm; rw [denote_store_eq] at hwp
              cases hdv : denoteArg (vsLocal ++ pushTup ivs vsOuter) v with
              | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
              | some vv =>
                rw [hdv] at hwp
                cases hda : denoteArg (vsLocal ++ pushTup ivs vsOuter) a with
                | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
                | some va =>
                  rw [hda] at hwp; dsimp only [wp] at hwp
                  obtain ⟨hStOk, hk⟩ := hwp
                  have hvOk := argToSym_correct henv v hdv; rw [hv] at hvOk
                  rcases hvOk with ⟨sb, so, val, hsrcEv, hvEq, hloadImp⟩
                  obtain ⟨db, doff, hdstEv, hdstPtr⟩ :=
                    matchAddr_correct (argToSym_correct henv a hda) hma
                  let st : CopyStream := { is64, src := srcAddr, dst := dstAddr }
                  let cst : ConcCopyStream :=
                    { is64, srcBase := sb, srcOff := so, srcIvIdx := srcAddr.ivIdx,
                      dstBase := db, dstOff := doff, dstIvIdx := dstAddr.ivIdx }
                  have hcstEv : evalCopyStream vsOuter st = some cst := by
                    dsimp only [evalCopyStream, st, cst]; rw [hsrcEv, hdstEv]; rfl
                  have hcAcc' : evalCopyStreams vsOuter (st :: acc).reverse =
                      some (cAcc ++ [cst]) := by
                    rw [List.reverse_cons]; exact evalCopyStreams_append_singleton hcAcc hcstEv
                  have hPref : ∃ cTail', cAll = (cAcc ++ [cst]) ++ cTail' := by
                    obtain ⟨tail', htail'⟩ := (matchCopyTail_prefix hm).1
                    rw [htail'] at hcAll
                    obtain ⟨cA', cR', hA', _, hEq'⟩ := evalCopyStreams_append_inv hcAll
                    rw [hcAcc'] at hA'; cases hA'; exact ⟨cR', hEq'⟩
                  have hcstIn : cst ∈ cAll := by obtain ⟨_, hcT⟩ := hPref; rw [hcT]; simp
                  obtain ⟨bs, hlb0, hlenBs, hstMem⟩ := hloadImp (hAllDisj cst hcstIn)
                  have hlb0' : m0.loadBytes (cst.srcPtr (ivW is32) isTwo ivs)
                      cst.elemBytes = some bs := hlb0
                  have hlenBs' : bs.length = cst.elemBytes := hlenBs
                  have hvvEq : storeMem m t va.val vv.val =
                      m.storeBytes (cst.dstPtr (ivW is32) isTwo ivs) bs := by
                    subst htEq; rw [sigma_val_eq hvEq, hstMem, hdstPtr]; rfl
                  have hdstIn : (cst.dstPtr (ivW is32) isTwo ivs, bs.length) ∈
                      stepDstRanges (ivW is32) isTwo ivs cAll := by
                    rw [hlenBs']; exact List.mem_map.mpr ⟨cst, hcstIn, rfl⟩
                  have hStOk0 : ∀ j < cst.elemBytes,
                      (m0.get? (cst.dstPtr (ivW is32) isTwo ivs + BitVec.ofNat 64 j)).isSome =
                        true := by
                    rw [storeOk_of_dom hdom, storeOk_iff_forall_mem] at hStOk
                    intro j hj
                    have htb : t.bytes = cst.elemBytes := by subst htEq; cases is64 <;> rfl
                    have hdstEq : cst.dstPtr (ivW is32) isTwo ivs = va.val := hdstPtr.symm
                    rw [hdstEq]; exact hStOk j (htb ▸ hj)
                  have hdom' : ∀ q, ((storeMem m t va.val vv.val).get? q).isSome =
                      (m0.get? q).isSome := fun q => by
                    rw [hvvEq, storeBytes_preserves_dom m _ bs (fun j hj => by
                      rw [hdom]; exact hStOk0 j (hlenBs' ▸ hj)), hdom]
                  have hagr' : MemAgreesOutside (stepDstRanges (ivW is32) isTwo ivs cAll) m0
                      (storeMem m t va.val vv.val) := by
                    rw [hvvEq]; exact memAgreesOutside_storeBytes (hagr rfl) hdstIn
                  have hmEq' : storeMem m t va.val vv.val =
                      applyCopyPoisonBytes (ivW is32) isTwo ivs m0 (cAcc ++ [cst]) none m0 := by
                    rw [applyCopyPoisonBytes_none, applyCopyBytes_append, ← hmEq0, hvvEq]
                    dsimp only [applyCopyBytes]; rw [hlb0']
                  have hokAcc' : Step1Ok (ivW is32) isTwo ivs m0 (cAcc ++ [cst]) := by
                    intro s hs; rw [List.mem_append, List.mem_singleton] at hs
                    rcases hs with h1 | rfl
                    · exact hokAcc s h1
                    · exact ⟨by rw [hlb0']; rfl, hStOk0⟩
                  exact matchCopyTail_spec hAllDisj henv hcAll hcAcc' hPref hmEq' (fun _ => hagr')
                    hdom' hokAcc' hm hk
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | const w' c =>
        rw [hv] at hm; dsimp only at hm
        by_cases hw32 : w' = 32
        · subst hw32; rw [dite_eq_left rfl] at hm
          by_cases ht : (t == i32) = true
          · simp only [ht, ↓reduceIte] at hm; obtain rfl := beq_iff_eq.mp ht
            cases acc with
            | nil => cases hm
            | cons st rest =>
              cases rest with
              | cons _ _ => cases hm
              | nil =>
                dsimp only at hm
                by_cases his : (!st.is64) = true
                · simp only [his, ↓reduceIte] at hm
                  have hisF : st.is64 = false := by cases h : st.is64 <;> simp [h] at his ⊢
                  cases hma : matchAddr is32 2 (argToSym is32 (numIVs isTwo) env a) with
                  | none => rw [hma] at hm; cases hm
                  | some pAddr =>
                    rw [hma] at hm; dsimp only at hm
                    by_cases hp : (pAddr == st.src) = true
                    · simp only [hp, ↓reduceIte] at hm; obtain rfl := beq_iff_eq.mp hp
                      rw [denote_store_eq] at hwp
                      cases hdv : denoteArg (vsLocal ++ pushTup ivs vsOuter) v with
                      | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
                      | some vv =>
                        rw [hdv] at hwp
                        cases hda : denoteArg (vsLocal ++ pushTup ivs vsOuter) a with
                        | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
                        | some va =>
                          rw [hda] at hwp; dsimp only [wp] at hwp
                          obtain ⟨hStOk, hk⟩ := hwp
                          have hvOk := argToSym_correct henv v hdv; rw [hv] at hvOk
                          obtain ⟨pb, po, hpEv, hpPtr⟩ :=
                            matchAddr_correct (argToSym_correct henv a hda) hma
                          rw [List.reverse_singleton] at hcAcc
                          dsimp only [evalCopyStreams] at hcAcc
                          cases hcs : evalCopyStream vsOuter st with
                          | none => rw [hcs] at hcAcc; cases hcAcc
                          | some cst =>
                            rw [hcs] at hcAcc; injection hcAcc with hcAcc; subst hcAcc
                            have hcs0 := hcs
                            dsimp only [evalCopyStream] at hcs; rw [hpEv] at hcs
                            dsimp only [Bind.bind, Option.bind] at hcs
                            cases hds : evalAddrSpec vsOuter st.dst with
                            | none => rw [hds] at hcs; cases hcs
                            | some dpair =>
                              rw [hds] at hcs; injection hcs with hcs
                              have hCstSrc : cst.srcPtr (ivW is32) isTwo ivs = va.val := by
                                subst hcs; dsimp only [ConcCopyStream.srcPtr, ConcCopyStream.shift]
                                rw [hisF]; exact hpPtr.symm
                              have hStoreEq : storeMem m i32 va.val vv.val =
                                  m.storeBytes (cst.srcPtr (ivW is32) isTwo ivs) (u32Bytes c) := by
                                rw [sigma_val_eq hvOk, hCstSrc, storeMem_i32_eq_u32Bytes]
                              have hdom' : ∀ q, ((storeMem m i32 va.val vv.val).get? q).isSome =
                                  (m0.get? q).isSome := fun q => by
                                rw [hStoreEq, storeBytes_preserves_dom m _ (u32Bytes c)
                                  (fun j hj => by
                                    rw [hCstSrc]; rw [storeOk_iff_forall_mem] at hStOk
                                    rw [u32Bytes_length] at hj; exact hStOk j hj), hdom]
                              have hmEq' : storeMem m i32 va.val vv.val =
                                  applyCopyPoisonBytes (ivW is32) isTwo ivs m0 [cst] (some c) m0 :=
                                by dsimp only [applyCopyPoisonBytes]; rw [hStoreEq, ← hmEq0]
                              exact matchCopyTail_spec hAllDisj henv hcAll
                                (by rw [List.reverse_singleton]; dsimp only [evalCopyStreams]
                                    rw [hcs0]; rfl)
                                hpre hmEq' (fun h => by cases h) hdom' hokAcc hm hk
                    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
                · simp only [his, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
        · rw [dite_eq_right hw32] at hm; cases hm
      | _ => rw [hv] at hm; cases hm
  | vsLocal, env, acc, _, _, .jump j args, _, _, henv, hcAll, hcAcc, _, hmEq, _, _, hokAcc, hm,
      hwp => by
    dsimp only [matchCopyTail] at hm
    by_cases hc : (j == 0 && !acc.isEmpty && checkJump0Inc is32 isTwo env args) = true
    · rw [ite_eq_left hc] at hm; cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨rfl, _⟩, hinc⟩
      rw [hcAll] at hcAcc; cases hcAcc; rw [denote_jump_eq] at hwp
      cases hda : denoteArgs (vsLocal ++ pushTup ivs vsOuter) args with
      | none =>
        rw [hda] at hwp
        cases hl : lookupL (⟨ivSig (ivW is32) isTwo, JLoop⟩ :: lsOuter) _ 0 <;>
          (rw [hl] at hwp; exact False.elim (wp_hlt_false hwp))
      | some vargs =>
        rw [hda] at hwp
        obtain ⟨hts, hvals⟩ := checkJump0Inc_correct henv args vargs hda hinc
        subst hts
        rw [StepSimp.lookupL_zero] at hwp; dsimp only [wp] at hwp; dsimp only at hvals
        rw [hvals, hmEq] at hwp; exact ⟨hokAcc, hwp⟩
    · rw [ite_eq_right hc] at hm; cases hm
  | _, _, _, _, _, .roAddr .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .fnAddr .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .call .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .callTable .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .callInd .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .stackalloc .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .jnz .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .ret _, _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .exit .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .hlt, _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .group .., _, _, _, _, _, _, _, _, _, _, hm, _ => by cases hm

/-- Main scalar-body step extraction: given `wp` of a matched copy-loop body at `ivs` with
`cond(iv_c, bnd) = true` and `src ⊥ dst` disjointness for `cAll`, extracts `Step1Ok` and
`JLoop (ivs + 1) (applyCopyPoisonBytes ... cAll poison? m0 m0)`. -/
public theorem matchCopyBody_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx : Nat}
    {JLoop : Cont (ivSig (ivW is32) isTwo)}
    {ivs : Tup Val (ivSig (ivW is32) isTwo)}
    {bnd : Arg K (.bits (ivW is32))} {bndA : Arg Val (.bits (ivW is32))}
    {m0 : Mem 64} {cAll : List ConcCopyStream} {poison? : Option (BitVec 32)}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hCond : (if isLt then decide (ivTupVal (ivW is32) isTwo ivs ivIdx < bndA.val)
              else decide (ivTupVal (ivW is32) isTwo ivs ivIdx ≤ bndA.val)) = true)
    (hAllDisj : ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges (ivW is32) isTwo ivs cAll)
      (s.srcPtr (ivW is32) isTwo ivs) s.elemBytes) :
    ∀ {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
      {tf : TFlat rs} {streams : List CopyStream},
      SymEnvMatch vsOuter is32 isTwo ivs m0 (stepDstRanges (ivW is32) isTwo ivs cAll) vsLocal env →
      evalCopyStreams vsOuter streams = some cAll →
      matchCopyBody is32 isTwo env tf = some (⟨isLt, ivIdx, bnd⟩, streams, poison?) →
      wp Γ Q X (denote Val Cont tf (vsLocal ++ pushTup ivs vsOuter)
        (⟨ivSig (ivW is32) isTwo, JLoop⟩ :: lsOuter)) m0 →
      Step1Ok (ivW is32) isTwo ivs m0 cAll ∧
      JLoop (ivTupAdd (ivW is32) isTwo ivs (BitVec.ofNat (ivW is32) 1))
        (applyCopyPoisonBytes (ivW is32) isTwo ivs m0 cAll poison? m0)
  | vsLocal, env, .let_ op _, _, henv, hcAll, hm, hwp => by
    dsimp only [matchCopyBody] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; rw [denote_let_eq] at hwp
      cases hda : denoteArgs (vsLocal ++ pushTup ivs vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [wp] at hwp
        obtain ⟨res, hres, henv'⟩ := evalSymOp_wp henv op hda hwp
        rw [pushTup_append_assoc] at hres
        exact matchCopyBody_spec hBnd hCond hAllDisj henv' hcAll hm hres
    · rw [ite_eq_right hpure] at hm; cases hm
  | vsLocal, env, .jnz c _ _, _, henv, hcAll, hm, hwp => by
    dsimp only [matchCopyBody] at hm; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg (vsLocal ++ pushTup ivs vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some vc =>
      rw [hdc] at hwp; dsimp only [wp] at hwp
      cases hcSym : argToSym is32 (numIVs isTwo) env c with
      | cmpU w isLt' ivIdx' b' =>
        rw [hcSym] at hm; dsimp only at hm
        by_cases hw : w = ivW is32
        · subst hw; rw [dite_eq_left rfl] at hm
          by_cases hiv : ivIdx' < numIVs isTwo
          · rw [ite_eq_left hiv] at hm
            rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, htail, heq⟩; cases heq
            rw [(argToSym_cmpU_wp henv hdc hcSym hBnd).trans hCond] at hwp
            exact matchCopyTail_spec hAllDisj henv hcAll rfl ⟨cAll, rfl⟩ rfl
              (fun _ _ _ => rfl) (fun _ => rfl) (fun _ h => by cases h) htail (hwp.1 rfl)
          · rw [ite_eq_right hiv] at hm; cases hm
        · rw [dite_eq_right hw] at hm; cases hm
      | _ => rw [hcSym] at hm; cases hm
  | _, _, .roAddr .., _, _, _, hm, _ | _, _, .fnAddr .., _, _, _, hm, _
  | _, _, .load .., _, _, _, hm, _ | _, _, .store .., _, _, _, hm, _
  | _, _, .call .., _, _, _, hm, _ | _, _, .callTable .., _, _, _, hm, _
  | _, _, .callInd .., _, _, _, hm, _ | _, _, .stackalloc .., _, _, _, hm, _
  | _, _, .jump .., _, _, _, hm, _ | _, _, .ret _, _, _, _, hm, _
  | _, _, .exit .., _, _, _, hm, _ | _, _, .hlt, _, _, _, hm, _
  | _, _, .group .., _, _, _, hm, _ => by cases hm

end CopyWiden

end LeanQbe.T
