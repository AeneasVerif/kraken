module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0
public import LeanQbe.T.Wf
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas
import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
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
3. Symbolic evaluator and copy-body matcher soundness (`evalSymOp_wp`, `matchCopyTail_spec`,
   `matchCopyBody_spec`).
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
  change (List.mapM id (List.map (fun i => m.get? (a + BitVec.ofNat 64 i)) (List.range n1)) >>= fun
    bs1 =>
    List.mapM id (List.map (fun x => m.get? (a + BitVec.ofNat 64 (n1 + x))) (List.range n2)) >>=
      fun bs2 =>
    pure (bs1 ++ bs2)) = _
  rw [hmap2]
  cases h1 : List.mapM id (List.map (fun i => m.get? (a + BitVec.ofNat 64 i)) (List.range n1)) with
  | none => rfl
  | some bs1 =>
    cases h2 : List.mapM id
        (List.map (fun x => m.get? (a + BitVec.ofNat 64 n1 + BitVec.ofNat
          64 x)) (List.range n2)) with
    | none => simp
    | some bs2 => simp

private theorem mapM_id_getElem : ∀ (l : List (Option UInt8)) (ys : List UInt8),
    List.mapM id l = some ys → ∀ j (hj : j < l.length) (hy : j < ys.length), l[j] = some ys[j]
  | [], _, _, j, hj, _ => by cases hj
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
          have hj0 : j = 0 := (by simpa using hj2); subst hj0; simp [List.getElem_drop]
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
      intro m n h z; subst h; exact BitVec.setWidth_eq _
    have hsw : (toBits t v).setWidth (8 * t.bytes) = BitVec.ofInt (8 * t.bytes) (Int.ofBytes bs) :=
      by
      cases t with
      | bool => exact absurd rfl hnb
      | bits n =>
        simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hl
        subst hl; dsimp only [toBits, ofBits]
        exact hswOfInt hsize _
      | float f =>
        simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hl
        subst hl; dsimp only [toBits, ofBits]
        exact hswOfInt hsize _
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

private theorem loadBytes_isSome_iff_forall (m : Mem 64) (a : BitVec 64) (n : Nat) :
    (m.loadBytes a n).isSome = true ↔ ∀ i < n, (m.get? (a + BitVec.ofNat 64 i)).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨bs, hbs⟩ i hi
    exact Option.isSome_iff_exists.mpr ⟨_, (loadBytes_eq_some_iff_get?.mp hbs).2 i hi⟩
  · intro hall
    induction n with
    | zero => exact ⟨[], by simp [mem_loadBytes_def]⟩
    | succ k ih =>
      obtain ⟨bs, hbs⟩ := ih fun i hi => hall i (by omega)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall k (by omega))
      refine ⟨bs ++ [b], ?_⟩; rw [loadBytes_add, hbs]
      have h1 : m.loadBytes (a + BitVec.ofNat 64 k) 1 = some [b] := by
        rw [loadBytes_eq_some_iff_get?]
        refine ⟨rfl, fun i hi => by have hi0 : i = 0 := (by omega); subst hi0; simpa using hb⟩
      simp [h1]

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
  rw [storeMem_eq_storeBytes]
  rfl

private theorem splatU32To64_eq_or (c : BitVec 32) :
    splatU32To64 c = c.setWidth 64 ||| (c.setWidth 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [splatU32To64, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · by_cases h32 : i < 32
    · simp [h64, h32]
    · have hge : 32 ≤ i := by omega
      have hlt : i - 32 < 32 := by omega
      have hlt64 : i - 32 < 64 := by omega
      simp [h64, h32, hge, hlt, hlt64]
  · have h32 : ¬(i < 32) := by omega
    simp [h64, h32]

public theorem storeMem_i64_splatU32 (m : Mem 64) (a : BitVec 64) (c : BitVec 32) :
    storeMem m i64 a (splatU32To64 c) = m.storeBytes a (u32Bytes c ++ u32Bytes c) := by
  rw [storeMem_eq_storeBytes, splatU32To64_eq_or]
  have hsp := (ZeroPeel.splatVal64_spec (t := i32) c (shift := 2)
    (fill64 := c.setWidth 64 ||| (c.setWidth 64 <<< 32)) rfl).2.2.2
  rw [show (8 >>> 2) = 2 from rfl, List.replicate_succ, List.replicate_succ, List.replicate_zero,
    List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil] at hsp
  change m.storeBytes a (Int.toBytes 8 (c.setWidth 64 ||| (c.setWidth 64 <<< 32)).toInt) = _
  rw [hsp]
  rfl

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
private def ConcCopyStream.elemTy (s : ConcCopyStream) : Ty := if s.is64 then i64 else i32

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

public theorem interval_sub_addr_ne {loA loB : BitVec 64} {lenA lenB offA lenA' offB lenB' i j :
  Nat}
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
    rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by omega : lenA < 2 ^ 64), Nat.mod_eq_of_lt hA] at h
    exact h
  · right
    rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by omega : lenB < 2 ^ 64), Nat.mod_eq_of_lt hB] at h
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
  unfold ivTupVal64
  rw [ivTupVal_add]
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
  constructor
  · dsimp only [ConcCopyStream.srcPtr, ConcCopyStream.shift, ConcCopyStream.elemBytes]
    rw [ivTupVal64_add_of_noWrap hnw hk hsrc]
    exact hsh s.srcBase s.srcOff _ s.is64
  · dsimp only [ConcCopyStream.dstPtr, ConcCopyStream.shift, ConcCopyStream.elemBytes]
    rw [ivTupVal64_add_of_noWrap hnw hk hdst]
    exact hsh s.dstBase s.dstOff _ s.is64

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
    refine ⟨⟨hnw.1, fun hw32 idx _ => ?_⟩,
      by omega,
      fun s hs => by
        have ⟨hsi, hdi, _, _⟩ := hst s hs
        exact ⟨hsi, hdi, by unfold IntervalNoWrap; simpa using (s.srcPtr w isTwo _).isLt,
          by unfold IntervalNoWrap; simpa using (s.dstPtr w isTwo _).isLt⟩,
      fun s1 _ s2 _ => by unfold IntervalsDisj; simp; omega,
      fun i j hi hj _ => by unfold IntervalsDisj; simp; omega⟩
    subst hw32
    have hlt := (ivTupVal 32 isTwo (ivTupAdd 32 isTwo ivs (BitVec.ofNat 32 2)) idx).isLt
    omega
  · have hlt2 : 2 < rem := by omega
    have hnw' : IvNoWrap w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) (rem - 2) := by
      refine ⟨hnw.1, fun hw32 idx hidx => ?_⟩
      subst hw32
      have h0 := hnw.2 rfl idx hidx
      rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h2 : 2 % 2 ^ 32 = 2 := by decide
      rw [h2, Nat.mod_eq_of_lt (by omega)]
      omega
    have hptr : ∀ s ∈ streams,
        s.srcPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) =
          s.srcPtr w isTwo ivs + BitVec.ofNat 64 (2 * s.elemBytes) ∧
        s.dstPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) =
          s.dstPtr w isTwo ivs + BitVec.ofNat 64 (2 * s.elemBytes) := by
      intro s hs
      have ⟨hsi, hdi, _, _⟩ := hst s hs
      exact ptr_add_step hnw hlt2 hsi hdi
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
    refine ⟨hnw', by omega, ?_, ?_, ?_⟩
    · intro s hs
      have ⟨hsi, hdi, hsnw, hdnw⟩ := hst s hs
      have ⟨hps, hpd⟩ := hptr s hs
      rw [hps, hpd]
      exact ⟨hsi, hdi, (hshiftNW _ _ hsnw).2, (hshiftNW _ _ hdnw).2⟩
    · intro s1 hs1 s2 hs2
      have ⟨_, _, hsnw1, _⟩ := hst s1 hs1
      have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
      have ⟨hps1, _⟩ := hptr s1 hs1
      have ⟨_, hpd2⟩ := hptr s2 hs2
      rw [hps1, hpd2]
      have h1 := (hshiftNW _ _ hsnw1).1
      have h2 := (hshiftNW _ _ hdnw2).1
      have hmul1 : 2 * s1.elemBytes + (rem - 2) * s1.elemBytes = rem * s1.elemBytes := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hge]
      have hmul2 : 2 * s2.elemBytes + (rem - 2) * s2.elemBytes = rem * s2.elemBytes := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hge]
      have hd := hsd s1 hs1 s2 hs2
      unfold IntervalsDisj at hd ⊢
      rcases hd with h | h
      · left; rw [h1, h2]; omega
      · right; rw [h1, h2]; omega
    · intro i j hi hj hne
      have hs1 : streams[i] ∈ streams := List.getElem_mem hi
      have hs2 : streams[j] ∈ streams := List.getElem_mem hj
      have ⟨_, _, _, hdnw1⟩ := hst _ hs1
      have ⟨_, _, _, hdnw2⟩ := hst _ hs2
      have ⟨_, hpd1⟩ := hptr _ hs1
      have ⟨_, hpd2⟩ := hptr _ hs2
      rw [hpd1, hpd2]
      have h1 := (hshiftNW _ _ hdnw1).1
      have h2 := (hshiftNW _ _ hdnw2).1
      have hmul1 : 2 * streams[i].elemBytes + (rem - 2) * streams[i].elemBytes =
          rem * streams[i].elemBytes := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hge]
      have hmul2 : 2 * streams[j].elemBytes + (rem - 2) * streams[j].elemBytes =
          rem * streams[j].elemBytes := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hge]
      have hd := hdd i j hi hj hne
      unfold IntervalsDisj at hd ⊢
      rcases hd with h | h
      · left; rw [h1, h2]; omega
      · right; rw [h1, h2]; omega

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
    | nil => intro m _ _; rfl
    | cons s rest ih =>
      intro m hinvR hokR
      rcases hinvR with ⟨hnw, hrem60, hst, hsd, hdd⟩
      have hsIn : s ∈ s :: rest := List.mem_cons_self ..
      have ⟨hsi, hdi, hsnw, hdnw⟩ := hst s hsIn
      have ⟨hsLoad, _⟩ := hokR s hsIn
      obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp hsLoad
      have hbs2' : m0.loadBytes (s.srcPtr w isTwo ivs) (s.elemBytes + s.elemBytes) = some bs2 := by
        simpa [Nat.two_mul] using hbs2
      rw [loadBytes_add] at hbs2'
      cases hlb0 : m0.loadBytes (s.srcPtr w isTwo ivs) s.elemBytes with
      | none => rw [hlb0] at hbs2'; cases hbs2'
      | some bs0 =>
        rw [hlb0] at hbs2'
        cases hlb1 : m0.loadBytes (s.srcPtr w isTwo ivs + BitVec.ofNat
          64 s.elemBytes) s.elemBytes with
        | none => rw [hlb1] at hbs2'; cases hbs2'
        | some bs1 =>
          rw [hlb1] at hbs2'
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hbs2'
          have hlen0 := loadBytes_length hlb0
          have hlen1 := loadBytes_length hlb1
          have ⟨hps1, hpd1⟩ := ptr_add_step (s := s) hnw (by omega : 1 < rem) hsi hdi
          simp only [Nat.one_mul] at hps1 hpd1
          have hinvTail : CopyDisjInv w isTwo ivs rem rest := by
            refine ⟨hnw, hrem60, fun x hx => hst x (List.mem_cons_of_mem _ hx),
              fun x hx y hy => hsd x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy),
              fun i j hi hj hne => ?_⟩
            exact hdd (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)
          have hokTail : CopyStep2Ok w isTwo ivs m0 rest :=
            fun x hx => hokR x (List.mem_cons_of_mem _ hx)
          have hcomm : ∀ x ∈ rest, ∀ i < bs1.length, ∀ j < x.elemBytes,
              (s.dstPtr w isTwo ivs + BitVec.ofNat 64 s.elemBytes) + BitVec.ofNat 64 i ≠
                x.dstPtr w isTwo ivs + BitVec.ofNat 64 j := by
            intro x hx i hi j hj
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have ⟨_, _, _, hdnwX⟩ := hst _ (List.mem_cons_of_mem _ (List.getElem_mem hidx))
            have hdisjSX := hdd 0 (idx + 1) (by simp) (by simpa using hidx) (by omega)
            have heq0 : (s :: rest)[0] = s := rfl
            have heq1 : (s :: rest)[idx + 1]'(by simpa using hidx) = rest[idx] := rfl
            rw [heq0, heq1] at hdisjSX
            have hsubS : s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
              have : 2 * s.elemBytes ≤ rem * s.elemBytes := Nat.mul_le_mul_right _ hge
              omega
            have hsubX : 0 + rest[idx].elemBytes ≤ rem * rest[idx].elemBytes := by
              have : 1 * rest[idx].elemBytes ≤ rem * rest[idx].elemBytes :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            have hres := interval_sub_addr_ne hdnw hdnwX hdisjSX hsubS hsubX (hlen1 ▸ hi) hj
            simpa using hres
          dsimp only [applyWideCopyBytes, applyCopyBytes]
          rw [hbs2, hlb0, hps1, hlb1, hpd1]
          dsimp only
          have h2le : bs0.length + bs1.length ≤ 2 ^ 64 := by
            rw [hlen0, hlen1]; dsimp only [ConcCopyStream.elemBytes]; cases s.is64 <;> decide
          rw [← hbs2', ← storeBytes_append m (s.dstPtr w isTwo ivs) bs0 bs1 h2le,
            hlen0, ih _ hinvTail hokTail, storeBytes_comm_applyCopyBytes rest _ hcomm]
  exact hgen streams m0 hinv hok

/-! ## Section 3: Symbolic Evaluation & Copy-Body Matcher Soundness -/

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
  | none => exact ⟨baseA.val, 0#64, by simp [evalAddrSpec, hb, hoff]⟩
  | some o =>
    have hoWf : checkArg GOuter i64 o = true := by have h := hwf.2.1; rw [hoff] at h; exact h
    obtain ⟨oA, ho⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtx hoWf)
    exact ⟨baseA.val, oA.val, by simp [evalAddrSpec, hb, hoff, ho]⟩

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
      by simp [evalCopyStreams, evalCopyStream, hsrc, hdst, hcr]⟩

/-- Memory `m1` agrees with `m0` outside all byte ranges `(d, n) ∈ dsts`. -/
@[expose] public def MemAgreesOutside (dsts : List (BitVec 64 × Nat)) (m0 m1 : Mem 64) : Prop :=
  ∀ q : BitVec 64, (∀ p ∈ dsts, ∀ j < p.2, q ≠ p.1 + BitVec.ofNat 64 j) → m1.get? q = m0.get? q

/-- Byte range `[a, a + n)` is disjoint from every range in `dsts`. -/
@[expose] public def RangeDisjFrom (dsts : List (BitVec 64 × Nat)) (a : BitVec 64) (n : Nat) : Prop
  :=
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

/-- Semantic meaning of a symbolic `SymCopy` relative to `vsOuter`, `ivs`, fixed initial `m0`,
and fixed destination ranges `dsts`. -/
private def SymValOk (vsOuter : List ((t : Ty) × Val t)) (is32 isTwo : Bool)
    (ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo))
    (m0 : Mem 64) (dsts : List (BitVec 64 × Nat)) : SymCopy → ((t : Ty) × Val t) → Prop
  | .iv k, v => v = ⟨.bits (if is32 then 32 else 64), ivTupVal (if is32 then 32 else
    64) isTwo ivs k⟩
  | .ivZext k, v => is32 = true ∧ v = ⟨i64, ivTupVal64 (if is32 then 32 else 64) isTwo ivs k⟩
  | .outer64 idx0, v => ∃ x : BitVec 64, lookupV vsOuter i64 idx0 = some x ∧ v = ⟨i64, x⟩
  | .outer32 idx0, v => ∃ x : BitVec 32, lookupV vsOuter i32 idx0 = some x ∧ v = ⟨i32, x⟩
  | .const64 c, v => v = ⟨i64, c⟩
  | .const32 c, v => v = ⟨i32, c⟩
  | .add64 a b, v =>
    ∃ va vb : BitVec 64,
      SymValOk vsOuter is32 isTwo ivs m0 dsts a ⟨i64, va⟩ ∧
      SymValOk vsOuter is32 isTwo ivs m0 dsts b ⟨i64, vb⟩ ∧
      v = ⟨i64, va + vb⟩
  | .add32 a b, v =>
    ∃ va vb : BitVec 32,
      SymValOk vsOuter is32 isTwo ivs m0 dsts a ⟨i32, va⟩ ∧
      SymValOk vsOuter is32 isTwo ivs m0 dsts b ⟨i32, vb⟩ ∧
      v = ⟨i32, va + vb⟩
  | .shlConst64 a s, v =>
    ∃ va : BitVec 64, SymValOk vsOuter is32 isTwo ivs m0 dsts a ⟨i64, va⟩ ∧ v = ⟨i64, va <<< s⟩
  | .cmpU32 isLt k bnd, v =>
    ∃ (bA : Arg Val i32), is32 = true ∧ denoteArg vsOuter bnd = some bA ∧
      let ivVal : BitVec 32 := (ivTupVal64 (if is32 then 32 else 64) isTwo ivs k).setWidth 32
      v = ⟨.bool, if isLt then decide (ivVal < bA.val) else decide (ivVal ≤ bA.val)⟩
  | .cmpU64 isLt k bnd, v =>
    ∃ (bA : Arg Val i64), is32 = false ∧ denoteArg vsOuter bnd = some bA ∧
      let ivVal : BitVec 64 := ivTupVal64 (if is32 then 32 else 64) isTwo ivs k
      v = ⟨.bool, if isLt then decide (ivVal < bA.val) else decide (ivVal ≤ bA.val)⟩
  | .loaded is64 addr, v =>
    ∃ (sb so : BitVec 64) (val : Val (if is64 then i64 else i32)),
      evalAddrSpec vsOuter addr = some (sb, so) ∧
      v = ⟨if is64 then i64 else i32, val⟩ ∧
      let ptr := sb + ((ivTupVal64 (if is32 then 32 else 64) isTwo ivs addr.ivIdx + so) <<<
        (if is64 then 3 else 2))
      let eb := if is64 then 8 else 4
      RangeDisjFrom dsts ptr eb →
        ∃ bs, m0.loadBytes ptr eb = some bs ∧ bs.length = eb ∧
          ∀ m' dst, storeMem m' (if is64 then i64 else i32) dst val = m'.storeBytes dst bs
  | .other, _ => True

public def SymEnvMatch (vsOuter : List ((t : Ty) × Val t)) (is32 isTwo : Bool)
    (ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo))
    (m0 : Mem 64) (dsts : List (BitVec 64 × Nat))
    (vsLocal : List ((t : Ty) × Val t)) (env : Array SymCopy) : Prop :=
  env.size = vsLocal.length ∧
  ∀ idx (h : idx < vsLocal.length),
    SymValOk vsOuter is32 isTwo ivs m0 dsts env[env.size - 1 - idx]! vsLocal[idx]

public theorem symEnvMatch_empty {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)} :
    SymEnvMatch vsOuter is32 isTwo ivs m0 dsts [] #[] :=
  ⟨rfl, fun _ h => by cases h⟩

private theorem symEnvMatch_push1 {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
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
    have hsub : env.size + 1 - 1 - (j + 1) = env.size - 1 - j := by omega
    rw [hsub, Array.push_eq_append, array_getElem!_append_left env #[s] _ hlt]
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
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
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
  · have hge : env.size ≤ env.size + ts.length - 1 - idx := by omega
    rw [array_getElem!_append_right env _ _ hge (by omega)]
    have hlt2 : env.size + ts.length - 1 - idx - env.size < (ts.map fun
      _ => SymCopy.other).toArray.size := by
      rw [hlenOther]; omega
    rw [getElem!_pos (ts.map fun _ => SymCopy.other).toArray _ hlt2]
    have hoth : (ts.map fun
      _ => SymCopy.other).toArray[env.size + ts.length - 1 - idx - env.size]'hlt2 =
        SymCopy.other := by rw [List.getElem_toArray, List.getElem_map]
    rw [hoth]; trivial
  · have hlt2 : env.size + ts.length - 1 - idx < env.size := by omega
    have heq : env.size + ts.length - 1 - idx = env.size - 1 - (idx - ts.length) := by omega
    rw [array_getElem!_append_left env _ _ hlt2, heq,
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
    cases ivs with | mk v0 u =>
    cases u
    have h0 : idx = 0 := by dsimp [numIVs] at hlt; omega
    subst h0
    have hpt : pushTup (as := ivSig w false) (v0, ()) vsOuter = ⟨.bits w, v0⟩ :: vsOuter := rfl
    rw [hpt] at hl; dsimp only [lookupV, listGet?] at hl
    exact (castTy_some_eq hl).symm
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    have hpt : pushTup (as := ivSig w true) (v0, v1, ()) vsOuter =
        ⟨.bits w, v1⟩ :: ⟨.bits w, v0⟩ :: vsOuter := rfl
    rw [hpt] at hl
    cases idx with
    | zero =>
      dsimp only [lookupV, listGet?] at hl
      exact (castTy_some_eq hl).symm
    | succ j =>
      have hj : j = 0 := by dsimp [numIVs] at hlt; omega
      subst hj
      dsimp only [lookupV, listGet?] at hl
      exact (castTy_some_eq hl).symm

private theorem argToSym_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {t : Ty} (a : Arg K t) {va : Arg Val t}
    (hda : denoteArg (vsLocal ++ pushTup ivs vsOuter) a = some va) :
    SymValOk vsOuter is32 isTwo ivs m0 dsts (argToSym is32 (numIVs isTwo) env a) ⟨t, va.val⟩ := by
  cases a with
  | imm v =>
    dsimp only [denoteArg] at hda; cases hda
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rfl
      · by_cases h32 : n = 32
        · subst h32; rfl
        · unfold argToSym argToSym.match_1; dsimp only [argToSym._sparseCasesOn_1]
          rw [dite_eq_right h64, dite_eq_right h32]; trivial
    | _ => trivial
  | var idx =>
    dsimp only [K] at idx
    dsimp only [denoteArg] at hda
    cases hl : lookupV (vsLocal ++ pushTup ivs vsOuter) t idx with
    | none => rw [hl] at hda; cases hda
    | some x =>
      rw [hl] at hda; cases hda
      rw [argToSym_var]; dsimp only
      by_cases hlt : idx < env.size
      · simp only [hlt, ↓reduceIte]
        have hltL : idx < vsLocal.length := by have := hm.1; omega
        have hget : lookupV (vsLocal ++ pushTup ivs vsOuter) t idx =
            castTy vsLocal[idx].1 t vsLocal[idx].2 := by
          dsimp only [lookupV]
          rw [listGet?_eq_getElem?, List.getElem?_append_left hltL, List.getElem?_eq_getElem hltL]
        rw [hget] at hl
        have hsig : (⟨t, x⟩ : (u : Ty) × Val u) = vsLocal[idx] := by
          cases hpair : vsLocal[idx] with | mk ty val =>
          rw [hpair] at hl; dsimp only at hl
          exact (castTy_some_eq hl).symm
        dsimp only [Arg.val]; rw [hsig]; exact hm.2 idx hltL
      · simp only [hlt, ↓reduceIte]
        by_cases hlt2 : idx < env.size + numIVs isTwo
        · simp only [hlt2, ↓reduceIte]
          have hgeL : vsLocal.length ≤ idx := by have := hm.1; omega
          have hl' : lookupV (pushTup ivs vsOuter) t (idx - vsLocal.length) = some x :=
            (lookupV_append_drop vsLocal (pushTup ivs vsOuter) t idx hgeL).symm.trans hl
          have hsigIV := lookupV_pushTup_ivSig (by have := hm.1; omega) hl'
          by_cases hcond : ((is32 && t == i32) || (!is32 && t == i64)) = true
          · rw [ite_eq_left hcond]; dsimp only [SymValOk]
            rw [show env.size + numIVs isTwo - 1 - idx =
              numIVs isTwo - 1 - (idx - vsLocal.length) by have := hm.1; omega]
            exact hsigIV
          · rw [ite_eq_right hcond]; dsimp only [SymValOk]
        · rw [ite_eq_right hlt2]
          have hlOuter : lookupV vsOuter t (idx - (env.size + numIVs isTwo)) = some x := by
            have hgeL : vsLocal.length ≤ idx := by have := hm.1; omega
            have h1 := lookupV_append_drop vsLocal (pushTup ivs vsOuter) t idx hgeL
            have hlenIV : (pushTup ivs []).length = numIVs isTwo := by
              rw [pushTup_length]; cases isTwo <;> rfl
            have h2 := lookupV_append_drop (pushTup ivs []) vsOuter t (idx - vsLocal.length)
              (by have := hm.1; omega)
            rw [← pushTup_eq_append] at h2
            rw [show idx - vsLocal.length - (pushTup ivs []).length =
              idx - (env.size + numIVs isTwo) by have := hm.1; omega] at h2
            exact h2.symm.trans (h1.symm.trans hl)
          by_cases ht64 : t == i64
          · rw [ite_eq_left ht64]; dsimp only [SymValOk]
            obtain rfl := beq_iff_eq.mp ht64; exact ⟨x, hlOuter, rfl⟩
          · rw [ite_eq_right ht64]
            by_cases ht32 : t == i32
            · rw [ite_eq_left ht32]; dsimp only [SymValOk]
              obtain rfl := beq_iff_eq.mp ht32; exact ⟨x, hlOuter, rfl⟩
            · rw [ite_eq_right ht32]; dsimp only [SymValOk]

public theorem argToSym_cmpU32_wp {vsOuter : List ((t : Ty) × Val t)} {isTwo : Bool}
    {ivs : Tup Val (ivSig 32 isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter true isTwo ivs m0 dsts vsLocal env)
    {c : Arg K .bool} {vc : Arg Val .bool}
    (hdc : denoteArg (vsLocal ++ pushTup ivs vsOuter) c = some vc)
    {isLt : Bool} {ivIdx : Nat} {bnd : Arg K i32} {bndA : Arg Val i32}
    (hs : argToSym true (numIVs isTwo) env c = .cmpU32 isLt ivIdx bnd)
    (hbnd : denoteArg vsOuter bnd = some bndA) :
    vc.val = if isLt then decide (ivTupVal 32 isTwo ivs ivIdx < bndA.val)
      else decide (ivTupVal 32 isTwo ivs ivIdx ≤ bndA.val) := by
  have hok := argToSym_correct hm c hdc; rw [hs] at hok
  rcases hok with ⟨bA', _, hbA', hvEq⟩; rw [hbnd] at hbA'; cases hbA'
  have hsw : (ivTupVal64 32 isTwo ivs ivIdx).setWidth 32 = ivTupVal 32 isTwo ivs ivIdx := by
    dsimp only [ivTupVal64]; rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  have hv := sigma_val_eq hvEq
  change vc.val = (if isLt then decide ((ivTupVal64 32 isTwo ivs ivIdx).setWidth 32 < bndA.val)
    else decide ((ivTupVal64 32 isTwo ivs ivIdx).setWidth 32 ≤ bndA.val)) at hv
  rw [hv, hsw]

public theorem argToSym_cmpU64_wp {vsOuter : List ((t : Ty) × Val t)} {isTwo : Bool}
    {ivs : Tup Val (ivSig 64 isTwo)} {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter false isTwo ivs m0 dsts vsLocal env)
    {c : Arg K .bool} {vc : Arg Val .bool}
    (hdc : denoteArg (vsLocal ++ pushTup ivs vsOuter) c = some vc)
    {isLt : Bool} {ivIdx : Nat} {bnd : Arg K i64} {bndA : Arg Val i64}
    (hs : argToSym false (numIVs isTwo) env c = .cmpU64 isLt ivIdx bnd)
    (hbnd : denoteArg vsOuter bnd = some bndA) :
    vc.val = if isLt then decide (ivTupVal 64 isTwo ivs ivIdx < bndA.val)
      else decide (ivTupVal 64 isTwo ivs ivIdx ≤ bndA.val) := by
  have hok := argToSym_correct hm c hdc; rw [hs] at hok
  rcases hok with ⟨bA', _, hbA', hvEq⟩; rw [hbnd] at hbA'; cases hbA'
  have hsw : ivTupVal64 64 isTwo ivs ivIdx = ivTupVal 64 isTwo ivs ivIdx := BitVec.setWidth_eq _
  have hv := sigma_val_eq hvEq
  change vc.val = (if isLt then decide (ivTupVal64 64 isTwo ivs ivIdx < bndA.val)
    else decide (ivTupVal64 64 isTwo ivs ivIdx ≤ bndA.val)) at hv
  rw [hv, hsw]

private theorem symToOuter64_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 64} {a : Arg K i64}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i64, v⟩)
    (hm : symToOuter64 s = some a) :
    ∃ va : Arg Val i64, denoteArg vsOuter a = some va ∧ va.val = v := by
  cases s with
  | outer64 idx0 =>
    dsimp only [symToOuter64] at hm; cases hm
    rcases hs with ⟨x, hl, heq⟩
    have hx := sigma_val_eq heq; subst hx
    exact ⟨.var v, by simp [denoteArg, hl], rfl⟩
  | const64 c =>
    dsimp only [symToOuter64] at hm; cases hm
    have hx := sigma_val_eq hs; subst hx
    exact ⟨.imm v, rfl, rfl⟩
  | _ => dsimp only [symToOuter64] at hm; cases hm

private theorem symToOuter32_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 32} {a : Arg K i32}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i32, v⟩)
    (hm : symToOuter32 s = some a) :
    ∃ va : Arg Val i32, denoteArg vsOuter a = some va ∧ va.val = v := by
  cases s with
  | outer32 idx0 =>
    dsimp only [symToOuter32] at hm; cases hm
    rcases hs with ⟨x, hl, heq⟩
    have hx := sigma_val_eq heq; subst hx
    exact ⟨.var v, by simp [denoteArg, hl], rfl⟩
  | const32 c =>
    dsimp only [symToOuter32] at hm; cases hm
    have hx := sigma_val_eq hs; subst hx
    exact ⟨.imm v, rfl, rfl⟩
  | _ => dsimp only [symToOuter32] at hm; cases hm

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

public theorem evalSymOp_wp {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {ts : List Ty} (op : Op K ts) {valArgs : Tup (Arg Val) op.sig}
    (hargs : denoteArgs (vsLocal ++ pushTup ivs vsOuter) op.args = some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      SymEnvMatch vsOuter is32 isTwo ivs m0 dsts (pushTup res vsLocal)
        (env ++ (evalSymOp is32 (numIVs isTwo) env op).toArray) := by
  have hOther {ts' : List Ty} {op' : Op K ts'} {va' : Tup (Arg Val) op'.sig}
      {P' : Tup Val ts' → Prop} (hw' : op'.code.wp (vals va') P')
      (heq : evalSymOp is32 (numIVs isTwo) env op' = ts'.map fun _ => .other) :
      ∃ res : Tup Val ts', P' res ∧
        SymEnvMatch vsOuter is32 isTwo ivs m0 dsts (pushTup res vsLocal)
          (env ++ (evalSymOp is32 (numIVs isTwo) env op').toArray) := by
    obtain ⟨res, hres⟩ := OpCode.wp_exists _ _ hw'
    exact ⟨res, hres, heq ▸ symEnvMatch_push_other hm res⟩
  have hNone {ts' : List Ty} {op' : Op K ts'} {va' : Tup (Arg Val) op'.sig}
      {P' : Tup Val ts' → Prop} (hw' : op'.code.wp (vals va') P')
      (h1 : evalSymOp1 is32 (numIVs isTwo) env op' = none) :
      ∃ res : Tup Val ts', P' res ∧
        SymEnvMatch vsOuter is32 isTwo ivs m0 dsts (pushTup res vsLocal)
          (env ++ (evalSymOp is32 (numIVs isTwo) env op').toArray) :=
    hOther hw' (by dsimp only [evalSymOp]; rw [h1]; cases ts' with
      | nil => rfl | cons _ tl => cases tl <;> rfl)
  rcases op with ⟨code, args⟩; dsimp only at valArgs hargs hwp
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases ht64 : t = i64
    · subst ht64; rw [OpCode.wp_copy] at hwp; refine ⟨(va.val, ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, pushTup_singleton]
      exact symEnvMatch_push1 hm (argToSym_correct hm a hda)
    · by_cases ht32 : t = i32
      · subst ht32; rw [OpCode.wp_copy] at hwp; refine ⟨(va.val, ()), hwp, ?_⟩
        dsimp only [evalSymOp, evalSymOp1]
        rw [dite_eq_right ht64, dite_eq_left rfl, pushTup_singleton]
        exact symEnvMatch_push1 hm (argToSym_correct hm a hda)
      · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht64, dite_eq_right ht32])
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩; rcases valArgs with ⟨va, ⟨⟩⟩
    have hda := denoteArgs_singleton_some hargs
    by_cases hm32 : m = 32
    · subst hm32
      by_cases hn64 : n = 64
      · subst hn64
        cases hsa : argToSym is32 (numIVs isTwo) env a with
        | iv k =>
          cases is32 with
          | false =>
            exact hNone hwp (by
              dsimp only [evalSymOp1]
              rw [dite_eq_left rfl, ite_eq_left (by decide : (64 == 64) = true), hsa]; rfl)
          | true =>
            simp only [OpCode.wp_zext, vals, Arg.val] at hwp
            have hok := argToSym_correct hm a hda; rw [hsa] at hok
            have hval : va.val = ivTupVal 32 isTwo ivs k := sigma_val_eq hok
            refine ⟨(va.val.setWidth 64, ()), hwp, ?_⟩
            dsimp only [evalSymOp, evalSymOp1, pushTup]
            rw [dite_eq_left rfl, ite_eq_left (by decide : (64 == 64) = true), hsa]
            dsimp only; exact symEnvMatch_push1 hm ⟨rfl, by rw [hval]; rfl⟩
        | _ =>
          exact hNone hwp (by
            dsimp only [evalSymOp1]
            rw [dite_eq_left rfl, ite_eq_left (by decide : (64 == 64) = true), hsa])
      · exact hNone hwp (by
          dsimp only [evalSymOp1]
          rw [dite_eq_left rfl, ite_eq_right (fun h => hn64 (beq_iff_eq.mp h))])
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right hm32])
  | add t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    have ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht64 : t = i64
    · subst ht64
      simp only [OpCode.wp_add, vals, Arg.val, lift2] at hwp
      refine ⟨(va.val + vb.val, ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, pushTup_singleton]
      exact symEnvMatch_push1 hm ⟨va.val, vb.val, argToSym_correct hm a hda,
        argToSym_correct hm b hdb, rfl⟩
    · by_cases ht32 : t = i32
      · subst ht32
        simp only [OpCode.wp_add, vals, Arg.val, lift2] at hwp
        refine ⟨(va.val + vb.val, ()), hwp, ?_⟩
        dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_right ht64, dite_eq_left rfl,
          pushTup_singleton]
        exact symEnvMatch_push1 hm ⟨va.val, vb.val, argToSym_correct hm a hda,
          argToSym_correct hm b hdb, rfl⟩
      · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht64, dite_eq_right ht32])
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    have ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht64 : t = i64
    · subst ht64
      simp only [OpCode.wp_shl, vals, Arg.val, lift2] at hwp
      refine ⟨(va.val <<< (vb.val.toNat % 64), ()), hwp, ?_⟩
      dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl]
      change SymEnvMatch vsOuter is32 isTwo ivs m0 dsts
        (⟨i64, va.val <<< (vb.val.toNat % 64)⟩ :: vsLocal) (env.push _)
      cases hsb : argToSym is32 (numIVs isTwo) env b with
      | const64 c =>
        have hokb := argToSym_correct hm b hdb
        rw [hsb] at hokb
        have hvc : vb.val = c := sigma_val_eq hokb
        rw [hvc]
        exact symEnvMatch_push1 hm ⟨va.val, argToSym_correct hm a hda, rfl⟩
      | _ => exact symEnvMatch_push1 hm trivial
    · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht64])
  | cmp o t mk hmk =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases valArgs with ⟨va, vb, ⟨⟩⟩
    have ⟨hda, hdb⟩ := denoteArgs_pair_some hargs
    by_cases ht64 : t = i64
    · subst ht64; subst hmk
      cases is32 with
      | true =>
        exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_left rfl, ite_eq_left rfl])
      | false =>
        simp only [OpCode.wp_cmp, cast_eq, vals, Arg.val, liftCmp] at hwp
        refine ⟨(o.evalBits va.val vb.val, ()), hwp, ?_⟩
        dsimp only [evalSymOp, evalSymOp1, pushTup]
        rw [dite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]; dsimp only
        apply symEnvMatch_push1 hm
        have hoka := argToSym_correct hm a hda; have hokb := argToSym_correct hm b hdb
        have hok64 (isLt : Bool) {k : Nat} {bnd : Arg K i64} {bA : Arg Val i64} {vx vy : BitVec 64}
            (hx : vx = ivTupVal 64 isTwo ivs k) (hy : vy = bA.val)
            (hdb' : denoteArg vsOuter bnd = some bA) :
            SymValOk vsOuter false isTwo ivs m0 dsts (.cmpU64 isLt k bnd)
              ⟨i64.mask, if isLt then vx.ult vy else vx.ule vy⟩ := by
          refine ⟨bA, rfl, hdb', ?_⟩
          change (⟨Ty.bool, if isLt then vx.ult vy else vx.ule vy⟩ : (t : Ty) × Val t) =
            ⟨Ty.bool, if isLt then decide ((ivTupVal 64 isTwo ivs k).setWidth 64 < bA.val)
              else decide ((ivTupVal 64 isTwo ivs k).setWidth 64 ≤ bA.val)⟩
          rw [BitVec.setWidth_eq, hx, hy]
          cases isLt
          · rw [ite_eq_right Bool.false_ne_true]; rw [ite_eq_right Bool.false_ne_true]
            simp only [BitVec.ule, BitVec.le_def]
          · rw [ite_eq_left rfl]; rw [ite_eq_left rfl]; simp only [BitVec.ult, BitVec.lt_def]
        cases o with
        | ult | ule =>
          cases hsa : argToSym false (numIVs isTwo) env a with
          | iv k =>
            rw [hsa] at hoka
            cases hso : symToOuter64 (argToSym false (numIVs isTwo) env b) with
            | none => trivial
            | some _ =>
              obtain ⟨bA, hdbA, hvb⟩ := symToOuter64_correct hokb hso
              first
              | exact hok64 true (sigma_val_eq hoka) hvb.symm hdbA
              | exact hok64 false (sigma_val_eq hoka) hvb.symm hdbA
          | _ => trivial
        | ugt | uge =>
          cases hsb : argToSym false (numIVs isTwo) env b with
          | iv k =>
            rw [hsb] at hokb
            cases hso : symToOuter64 (argToSym false (numIVs isTwo) env a) with
            | none => trivial
            | some _ =>
              obtain ⟨bA, hdbA, hva⟩ := symToOuter64_correct hoka hso
              first
              | exact hok64 true (sigma_val_eq hokb) hva.symm hdbA
              | exact hok64 false (sigma_val_eq hokb) hva.symm hdbA
          | _ => trivial
        | _ => exact trivial
    · by_cases ht32 : t = i32
      · subst ht32; subst hmk
        cases is32 with
        | false =>
          exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right (by decide : i32 ≠ i64),
            dite_eq_left rfl, ite_eq_left (by decide : (!false) = true)])
        | true =>
          simp only [OpCode.wp_cmp, cast_eq, vals, Arg.val, liftCmp] at hwp
          refine ⟨(o.evalBits va.val vb.val, ()), hwp, ?_⟩
          dsimp only [evalSymOp, evalSymOp1, pushTup]
          rw [dite_eq_right (by decide : i32 ≠ i64), dite_eq_left rfl,
            ite_eq_right (by decide : (!true) = true → False)]; dsimp only
          apply symEnvMatch_push1 hm
          have hoka := argToSym_correct hm a hda; have hokb := argToSym_correct hm b hdb
          have hsw32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
            rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
          have hok32 (isLt : Bool) {k : Nat} {bnd : Arg K i32} {bA : Arg Val i32}
              {vx vy : BitVec 32} (hx : vx = ivTupVal 32 isTwo ivs k) (hy : vy = bA.val)
              (hdb' : denoteArg vsOuter bnd = some bA) :
              SymValOk vsOuter true isTwo ivs m0 dsts (.cmpU32 isLt k bnd)
                ⟨i32.mask, if isLt then vx.ult vy else vx.ule vy⟩ := by
            refine ⟨bA, rfl, hdb', ?_⟩
            change (⟨Ty.bool, if isLt then vx.ult vy else vx.ule vy⟩ : (t : Ty) × Val t) =
              ⟨Ty.bool, if isLt then
                decide (((ivTupVal 32 isTwo ivs k).setWidth 64).setWidth 32 < bA.val)
                else decide (((ivTupVal 32 isTwo ivs k).setWidth 64).setWidth 32 ≤ bA.val)⟩
            rw [hsw32, hx, hy]
            cases isLt
            · rw [ite_eq_right Bool.false_ne_true]; rw [ite_eq_right Bool.false_ne_true]
              simp only [BitVec.ule, BitVec.le_def]
            · rw [ite_eq_left rfl]; rw [ite_eq_left rfl]; simp only [BitVec.ult, BitVec.lt_def]
          cases o with
          | ult | ule =>
            cases hsa : argToSym true (numIVs isTwo) env a with
            | iv k =>
              rw [hsa] at hoka
              cases hso : symToOuter32 (argToSym true (numIVs isTwo) env b) with
              | none => trivial
              | some _ =>
                obtain ⟨bA, hdbA, hvb⟩ := symToOuter32_correct hokb hso
                first
                | exact hok32 true (sigma_val_eq hoka) hvb.symm hdbA
                | exact hok32 false (sigma_val_eq hoka) hvb.symm hdbA
            | _ => trivial
          | ugt | uge =>
            cases hsb : argToSym true (numIVs isTwo) env b with
            | iv k =>
              rw [hsb] at hokb
              cases hso : symToOuter32 (argToSym true (numIVs isTwo) env a) with
              | none => trivial
              | some _ =>
                obtain ⟨bA, hdbA, hva⟩ := symToOuter32_correct hoka hso
                first
                | exact hok32 true (sigma_val_eq hokb) hva.symm hdbA
                | exact hok32 false (sigma_val_eq hokb) hva.symm hdbA
            | _ => trivial
          | _ => exact trivial
      · exact hNone hwp (by dsimp only [evalSymOp1]; rw [dite_eq_right ht64, dite_eq_right ht32])
  | _ => exact hNone hwp rfl

private theorem matchLoopIdx64_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 64} {k : Nat}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i64, v⟩)
    (hm : matchLoopIdx64 is32 s = some k) :
    v = ivTupVal64 (if is32 then 32 else 64) isTwo ivs k := by
  cases s with
  | ivZext j =>
    dsimp only [matchLoopIdx64] at hm
    cases is32 <;> simp at hm
    subst hm; exact sigma_val_eq hs.2
  | iv j =>
    dsimp only [matchLoopIdx64] at hm
    cases is32 <;> simp at hm
    subst hm
    have hv : v = ivTupVal 64 isTwo ivs j := sigma_val_eq hs
    simpa [ivTupVal64, BitVec.setWidth_eq] using hv
  | _ => dsimp only [matchLoopIdx64] at hm; cases hm

private theorem matchOffLoop_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 64} {k : Nat} {off? : Option (Arg K i64)}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i64, v⟩)
    (hm : matchOffLoop is32 s = some (k, off?)) :
    ∃ off : BitVec 64,
      (match off? with | none => some 0#64 | some o => (denoteArg vsOuter o).map Arg.val) =
        some off ∧
      v = ivTupVal64 (if is32 then 32 else 64) isTwo ivs k + off := by
  cases s with
  | add64 a b =>
    rcases hs with ⟨va, vb, ha, hb, heq⟩
    have hv := sigma_val_eq heq; subst hv
    dsimp only [matchOffLoop] at hm
    cases hma : matchLoopIdx64 is32 a with
    | some ka =>
      rw [hma] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨o, ho, heq2⟩; cases heq2
      obtain ⟨oA, hdo, hvo⟩ := symToOuter64_correct hb ho
      exact ⟨oA.val, by simp [hdo], by rw [matchLoopIdx64_correct ha hma, hvo]⟩
    | none =>
      rw [hma] at hm
      cases hmb : matchLoopIdx64 is32 b with
      | some kb =>
        rw [hmb] at hm
        rcases Option.map_eq_some_iff.mp hm with ⟨o, ho, heq2⟩; cases heq2
        obtain ⟨oA, hdo, hvo⟩ := symToOuter64_correct ha ho
        exact ⟨oA.val, by simp [hdo], by rw [matchLoopIdx64_correct hb hmb, hvo, BitVec.add_comm]⟩
      | none => rw [hmb] at hm; cases hm
  | _ =>
    dsimp only [matchOffLoop] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq2⟩; cases heq2
    exact ⟨0#64, rfl, by rw [matchLoopIdx64_correct hs hk', BitVec.add_zero]⟩

private theorem matchAddr_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {s : SymCopy} {v : BitVec 64} {sh : Nat} {addr : AddrSpec}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨i64, v⟩)
    (hm : matchAddr is32 sh s = some addr) :
    ∃ sb so : BitVec 64, evalAddrSpec vsOuter addr = some (sb, so) ∧
      v = sb + ((ivTupVal64 (if is32 then 32 else 64) isTwo ivs addr.ivIdx + so) <<< sh) := by
  cases s with
  | add64 x y =>
    rcases hs with ⟨vx, vy, hx, hy, heq⟩
    have hv := sigma_val_eq heq; subst hv
    unfold matchAddr at hm; dsimp only at hm
    have hchk : ∀ (p idx : SymCopy) (vp vi : BitVec 64),
        SymValOk vsOuter is32 isTwo ivs m0 dsts p ⟨i64, vp⟩ →
        SymValOk vsOuter is32 isTwo ivs m0 dsts idx ⟨i64, vi⟩ →
        (match symToOuter64 p, idx with
          | some base, .shlConst64 inner sc =>
            if sc == sh then
              (matchOffLoop is32 inner).map fun (ivIdx, off?) => { base, off?, ivIdx }
            else none
          | _, _ => none) = some addr →
        ∃ sb so : BitVec 64, evalAddrSpec vsOuter addr = some (sb, so) ∧
          vp + vi = sb + ((ivTupVal64 (if is32 then 32 else
            64) isTwo ivs addr.ivIdx + so) <<< sh) := by
      intro p idx vp vi hp hi hc
      cases hp' : symToOuter64 p with
      | none => rw [hp'] at hc; cases hc
      | some base =>
        rw [hp'] at hc
        cases idx with
        | shlConst64 inner sc =>
          dsimp only at hc
          by_cases hsc : (sc == sh) = true
          · rw [ite_eq_left hsc] at hc
            have hsh : sc = sh := beq_iff_eq.mp hsc; subst hsh
            rcases Option.map_eq_some_iff.mp hc with ⟨⟨ivIdx, off?⟩, hmo, rfl⟩
            obtain ⟨bA, hdb, hvb⟩ := symToOuter64_correct hp hp'
            rcases hi with ⟨vin, hin, hvi⟩
            have hvi' := sigma_val_eq hvi; subst hvi'
            obtain ⟨so, hso, hvin⟩ := matchOffLoop_correct hin hmo
            refine ⟨bA.val, so, ?_, by rw [hvb, hvin]⟩
            cases off? with
            | none => simp_all [evalAddrSpec]
            | some o =>
              dsimp only at hso
              simp only [evalAddrSpec, hdb, Option.bind_eq_bind, Option.bind_some, hso]
          · rw [ite_eq_right hsc] at hc; cases hc
        | _ => cases hc
    cases hx' : symToOuter64 x with
    | none => rw [hx'] at hm; dsimp only at hm; rw [BitVec.add_comm]; exact hchk y x vy vx hy hx hm
    | some base =>
      cases y with
      | shlConst64 inner s =>
        by_cases hs' : (s == sh) = true
        · have hm' := hm; rw [hx'] at hm'; dsimp only at hm'; rw [ite_eq_left hs'] at hm'
          cases hmo : matchOffLoop is32 inner with
          | some _ =>
            rw [hmo, Option.map_some] at hm'
            exact hchk x (.shlConst64 inner s) vx vy hx hy
              (by rw [hx']; dsimp only; rw [ite_eq_left hs', hmo, Option.map_some]; exact hm')
          | none =>
            rw [hmo, Option.map_none] at hm'; dsimp only at hm'; rw [BitVec.add_comm]
            exact hchk (.shlConst64 inner s) x vy vx hy hx hm'
        · rw [hx'] at hm; dsimp only at hm; rw [ite_eq_right hs'] at hm
          rw [BitVec.add_comm]; exact hchk (.shlConst64 inner s) x vy vx hy hx hm
      | _ => rw [hx'] at hm; dsimp only at hm; rw [BitVec.add_comm]; exact hchk _ x vy vx hy hx hm
  | _ => dsimp only [matchAddr] at hm; cases hm

private theorem matchInc1_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {k : Nat} {s : SymCopy} {v : BitVec (if is32 then 32 else 64)}
    (hs : SymValOk vsOuter is32 isTwo ivs m0 dsts s ⟨.bits (if is32 then 32 else 64), v⟩)
    (hm : matchInc1 is32 k s = true) :
    v = ivTupVal (if is32 then 32 else 64) isTwo ivs k + BitVec.ofNat (if is32 then 32 else
      64) 1 := by
  unfold matchInc1 matchInc1.match_1 at hm
  cases s with
  | add32 a b =>
    dsimp only [matchInc1._sparseCasesOn_1] at hm
    cases a with
    | iv j =>
      dsimp only [matchInc1._sparseCasesOn_2] at hm
      cases b with
      | const32 c =>
        dsimp only [matchInc1._sparseCasesOn_3] at hm
        by_cases hc : c = 1#32
        · subst hc; rw [dite_eq_left rfl] at hm; dsimp only at hm
          have ⟨his32, hj⟩ := Bool.and_eq_true_iff.mp hm; subst his32
          obtain rfl := beq_iff_eq.mp hj; rcases hs with ⟨va, vb, ha, hb, heq⟩
          obtain rfl := sigma_val_eq heq; obtain rfl := sigma_val_eq ha
          obtain rfl := sigma_val_eq hb; rfl
        · rw [dite_eq_right hc] at hm; cases hm
      | _ => dsimp only [matchInc1._sparseCasesOn_3] at hm; cases hm
    | const32 c =>
      dsimp only [matchInc1._sparseCasesOn_2] at hm
      by_cases hc : c = 1#32
      · subst hc; rw [dite_eq_left rfl] at hm; dsimp only at hm
        cases b with
        | iv j =>
          dsimp only [matchInc1._sparseCasesOn_4] at hm
          have ⟨his32, hj⟩ := Bool.and_eq_true_iff.mp hm; subst his32
          obtain rfl := beq_iff_eq.mp hj; rcases hs with ⟨va, vb, ha, hb, heq⟩
          obtain rfl := sigma_val_eq heq; obtain rfl := sigma_val_eq ha
          obtain rfl := sigma_val_eq hb; exact BitVec.add_comm _ _
        | _ => dsimp only [matchInc1._sparseCasesOn_4] at hm; cases hm
      · rw [dite_eq_right hc] at hm; cases hm
    | _ => dsimp only [matchInc1._sparseCasesOn_2] at hm; cases hm
  | add64 a b =>
    dsimp only [matchInc1._sparseCasesOn_1] at hm
    cases a with
    | iv j =>
      dsimp only [matchInc1._sparseCasesOn_5] at hm
      cases b with
      | const64 c =>
        dsimp only [matchInc1._sparseCasesOn_6] at hm
        by_cases hc : c = 1#64
        · subst hc; rw [dite_eq_left rfl] at hm; dsimp only at hm
          have ⟨his32, hj⟩ := Bool.and_eq_true_iff.mp hm
          have hisF : is32 = false := by cases is32 <;> simp_all
          subst hisF; obtain rfl := beq_iff_eq.mp hj; rcases hs with ⟨va, vb, ha, hb, heq⟩
          obtain rfl := sigma_val_eq heq; obtain rfl := sigma_val_eq ha
          obtain rfl := sigma_val_eq hb; rfl
        · rw [dite_eq_right hc] at hm; cases hm
      | _ => dsimp only [matchInc1._sparseCasesOn_6] at hm; cases hm
    | const64 c =>
      dsimp only [matchInc1._sparseCasesOn_5] at hm
      by_cases hc : c = 1#64
      · subst hc; rw [dite_eq_left rfl] at hm; dsimp only at hm
        cases b with
        | iv j =>
          dsimp only [matchInc1._sparseCasesOn_4] at hm
          have ⟨his32, hj⟩ := Bool.and_eq_true_iff.mp hm
          have hisF : is32 = false := by cases is32 <;> simp_all
          subst hisF; obtain rfl := beq_iff_eq.mp hj; rcases hs with ⟨va, vb, ha, hb, heq⟩
          obtain rfl := sigma_val_eq heq; obtain rfl := sigma_val_eq ha
          obtain rfl := sigma_val_eq hb; exact BitVec.add_comm _ _
        | _ => dsimp only [matchInc1._sparseCasesOn_4] at hm; cases hm
      · rw [dite_eq_right hc] at hm; cases hm
    | _ => dsimp only [matchInc1._sparseCasesOn_5] at hm; cases hm
  | _ => dsimp only [matchInc1._sparseCasesOn_1] at hm; cases hm

private theorem checkJump0Inc_correct {vsOuter : List ((t : Ty) × Val t)} {is32 isTwo : Bool}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {dsts : List (BitVec 64 × Nat)}
    {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
    (hm : SymEnvMatch vsOuter is32 isTwo ivs m0 dsts vsLocal env)
    {ts : List Ty} (args : Tup (Arg K) ts) (vargs : Tup (Arg Val) ts)
    (hda : denoteArgs (vsLocal ++ pushTup ivs vsOuter) args = some vargs)
    (hinc : checkJump0Inc is32 isTwo env args = true) :
    ∃ hts : ts = ivSig (if is32 then 32 else 64) isTwo,
      hts ▸ vals vargs = ivTupAdd (if is32 then 32 else 64) isTwo ivs (BitVec.ofNat _ 1) := by
  cases ts with
  | nil => dsimp only [checkJump0Inc] at hinc; cases hinc
  | cons t0 rest =>
    cases t0 with
    | bits w0 =>
      cases rest with
      | nil =>
        rcases args with ⟨a0, ⟨⟩⟩; rcases vargs with ⟨va0, ⟨⟩⟩
        dsimp only [checkJump0Inc] at hinc; simp only [Bool.and_eq_true, beq_iff_eq] at hinc
        rcases hinc with ⟨⟨h2, rfl⟩, hinc0⟩
        have hisF : isTwo = false := by cases isTwo <;> simp_all
        subst hisF; rcases ivs with ⟨v0, ⟨⟩⟩
        have h0 := matchInc1_correct (argToSym_correct hm a0 (denoteArgs_singleton_some hda)) hinc0
        refine ⟨rfl, ?_⟩
        dsimp only [vals, Arg.val, ivTupAdd, ivTupVal] at h0 ⊢; rw [h0]
      | cons t1 rest2 =>
        cases t1 with
        | bits w1 =>
          cases rest2 with
          | nil =>
            rcases args with ⟨a0, a1, ⟨⟩⟩; rcases vargs with ⟨va0, va1, ⟨⟩⟩
            dsimp only [checkJump0Inc] at hinc; simp only [Bool.and_eq_true, beq_iff_eq] at hinc
            rcases hinc with ⟨⟨⟨⟨hisT, rfl⟩, rfl⟩, hinc0⟩, hinc1⟩; subst hisT
            have ⟨hda0, hda1⟩ := denoteArgs_pair_some hda
            have h0 := matchInc1_correct (argToSym_correct hm a0 hda0) hinc0
            have h1 := matchInc1_correct (argToSym_correct hm a1 hda1) hinc1
            rcases ivs with ⟨v0, v1, ⟨⟩⟩; refine ⟨rfl, ?_⟩
            dsimp only [vals, ivTupAdd, ivTupVal] at h0 h1 ⊢; simp [h0, h1]
          | cons _ _ => dsimp only [checkJump0Inc] at hinc; cases hinc
        | _ => dsimp only [checkJump0Inc] at hinc; cases hinc
    | _ => dsimp only [checkJump0Inc] at hinc; cases hinc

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
    rw [List.cons_append] at h
    dsimp only [evalCopyStreams] at h
    cases hc : evalCopyStream vsOuter s with
    | none => simp [hc] at h
    | some cs =>
      rw [hc] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases hr : evalCopyStreams vsOuter (xs ++ ys) with
      | none => simp [hr] at h
      | some cr =>
        rw [hr] at h; simp only [Option.bind_some, Option.some.injEq] at h
        obtain ⟨cA, cR, hA, hR, hEq⟩ := ih hr
        exact ⟨cs :: cA, cR, by simp [evalCopyStreams, hc, hA], hR, by rw [← h, hEq]; rfl⟩

private theorem evalCopyStreams_append_singleton {vsOuter : List ((t : Ty) × Val t)}
    {xs : List CopyStream} {cxs : List ConcCopyStream} {st : CopyStream} {cst : ConcCopyStream}
    (hxs : evalCopyStreams vsOuter xs = some cxs) (hst : evalCopyStream vsOuter st = some cst) :
    evalCopyStreams vsOuter (xs ++ [st]) = some (cxs ++ [cst]) := by
  induction xs generalizing cxs with
  | nil => cases hxs; simp [evalCopyStreams, hst]
  | cons x xs' ih =>
    dsimp only [evalCopyStreams] at hxs
    cases hx : evalCopyStream vsOuter x with
    | none => simp [hx] at hxs
    | some cx =>
      rw [hx] at hxs; simp only [Option.bind_eq_bind, Option.bind_some] at hxs
      cases hr : evalCopyStreams vsOuter xs' with
      | none => simp [hr] at hxs
      | some cr =>
        rw [hr] at hxs; simp only [Option.bind_some, Option.some.injEq] at hxs
        subst hxs
        simp [List.cons_append, evalCopyStreams, hx, ih hr]

private theorem matchCopyTail_prefix {rs : List Ty} {is32 isTwo : Bool} :
    ∀ {env : Array SymCopy} {acc : List CopyStream} {pIn : Option (BitVec 32)} {tf : TFlat rs}
      {sts : List CopyStream} {pOut : Option (BitVec 32)},
      matchCopyTail is32 isTwo env acc pIn tf = some (sts, pOut) →
      (∃ tl, sts = acc.reverse ++ tl) ∧ (pIn.isSome = true → sts = acc.reverse ∧ pOut = pIn)
  | env, acc, pIn, .let_ op k, sts, pOut, hm => by
    dsimp only [matchCopyTail] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; exact matchCopyTail_prefix hm
    · rw [ite_eq_right hpure] at hm; cases hm
  | env, acc, pIn, .load t a k, sts, pOut, hm => by
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      have hnp' : pIn.isSome = false := Bool.eq_false_iff.mpr hpoi
      by_cases ht32 : (t == i32) = true
      · rw [ite_eq_left ht32] at hm
        cases h1 : matchAddr is32 2 (argToSym is32 (numIVs isTwo) env a) with
        | none => rw [h1] at hm; cases hm
        | some _ =>
          rw [h1] at hm; exact ⟨(matchCopyTail_prefix hm).1, fun h => by rw [hnp'] at h; cases h⟩
      · rw [ite_eq_right ht32] at hm
        by_cases ht64 : (t == i64) = true
        · rw [ite_eq_left ht64] at hm
          cases h1 : matchAddr is32 3 (argToSym is32 (numIVs isTwo) env a) with
          | none => rw [h1] at hm; cases hm
          | some _ =>
            rw [h1] at hm; exact ⟨(matchCopyTail_prefix hm).1, fun h => by rw [hnp'] at h; cases h⟩
        · rw [ite_eq_right ht64] at hm; cases hm
  | env, acc, pIn, .store (t := t) v a k, sts, pOut, hm => by
    unfold matchCopyTail at hm; dsimp only at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      have hnp' : pIn.isSome = false := Bool.eq_false_iff.mpr hpoi
      cases h1 : argToSym is32 (numIVs isTwo) env v with
      | loaded is64 sA =>
        rw [h1] at hm; dsimp only at hm
        by_cases hlen : acc.length ≥ 4
        · simp only [hlen, ↓reduceIte] at hm; cases hm
        · simp only [hlen, ↓reduceIte] at hm
          by_cases ht : (t == if is64 then i64 else i32) = true
          · simp only [ht, ↓reduceIte] at hm
            cases h2 : matchAddr is32 (if is64 then 3 else
              2) (argToSym is32 (numIVs isTwo) env a) with
            | none => rw [h2] at hm; cases hm
            | some dA =>
              rw [h2] at hm
              obtain ⟨tl, htl⟩ := (matchCopyTail_prefix hm).1
              exact ⟨⟨{ is64, src := sA, dst := dA } :: tl, by
                simpa [List.reverse_cons, List.append_assoc] using htl⟩,
                fun h => by rw [hnp'] at h; cases h⟩
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | const32 c =>
        rw [h1] at hm; dsimp only at hm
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
                    exact ⟨⟨[], by simpa using hEq⟩, fun h => by rw [hnp'] at h; cases h⟩
                  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
              · simp only [his, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | _ => rw [h1] at hm; cases hm
  | env, acc, pIn, .jump j args, sts, pOut, hm => by
    cases j with
    | zero =>
      unfold matchCopyTail at hm
      by_cases hemp : acc.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hm; cases hm
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hinc : checkJump0Inc is32 isTwo env args = true
        · simp only [hinc, ↓reduceIte] at hm; cases hm
          exact ⟨⟨[], by simp⟩, fun _ => ⟨rfl, rfl⟩⟩
        · simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
    | succ _ => unfold matchCopyTail at hm; cases hm
  | _, _, _, .call .., _, _, hm
  | _, _, _, .jnz .., _, _, hm
  | _, _, _, .ret _, _, _, hm
  | _, _, _, .exit .., _, _, hm
  | _, _, _, .hlt, _, _, hm
  | _, _, _, .group .., _, _, hm => by unfold matchCopyTail at hm; cases hm

/-- Per-step scalar load/store well-definedness for all streams in `csts` at `ivs` in `m0`. -/
@[expose] public def Step1Ok (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (m0 : Mem 64) (csts : List ConcCopyStream) : Prop :=
  ∀ s ∈ csts,
    (m0.loadBytes (s.srcPtr w isTwo ivs) s.elemBytes).isSome = true ∧
    ∀ j < s.elemBytes, (m0.get? (s.dstPtr w isTwo ivs + BitVec.ofNat 64 j)).isSome = true

private theorem matchCopyTail_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo : Bool}
    {JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {m0 : Mem 64} {cAll : List ConcCopyStream} {pOut : Option (BitVec 32)}
    (hAllDisj : ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges (if is32 then 32 else 64) isTwo ivs cAll)
      (s.srcPtr (if is32 then 32 else 64) isTwo ivs) s.elemBytes) :
    ∀ {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy} {acc : List CopyStream}
      {cAcc : List ConcCopyStream} {pIn : Option (BitVec 32)} {tf : TFlat rs}
      {streams : List CopyStream} {m : Mem 64},
      SymEnvMatch vsOuter is32 isTwo ivs m0 (stepDstRanges _ isTwo ivs cAll) vsLocal env →
      evalCopyStreams vsOuter streams = some cAll →
      evalCopyStreams vsOuter acc.reverse = some cAcc →
      (∃ cTail, cAll = cAcc ++ cTail) →
      m = applyCopyPoisonBytes _ isTwo ivs m0 cAcc pIn m0 →
      (pIn = none → MemAgreesOutside (stepDstRanges _ isTwo ivs cAll) m0 m) →
      (∀ q, (m.get? q).isSome = (m0.get? q).isSome) →
      Step1Ok _ isTwo ivs m0 cAcc →
      matchCopyTail is32 isTwo env acc pIn tf = some (streams, pOut) →
      wp Γ Q X (denote Val Cont tf (vsLocal ++ pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m →
      Step1Ok _ isTwo ivs m0 cAll ∧
      JLoop (ivTupAdd _ isTwo ivs (BitVec.ofNat _ 1))
        (applyCopyPoisonBytes _ isTwo ivs m0 cAll pOut m0)
  | vsLocal, env, acc, cAcc, pIn, .let_ (ts := ts) op k, streams, m,
      henv, hcAll, hcAcc, hpre, hmEq, hagr, hdom, hokAcc, hm, hwp => by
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
  | vsLocal, env, acc, cAcc, pIn, .load t a k, streams, m,
      henv, hcAll, hcAcc, hpre, hmEq, hagr, hdom, hokAcc, hm, hwp => by
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      have hpNone : pIn = none := by cases pIn with | none => rfl | some _ => exact absurd rfl hpoi
      subst hpNone
      rw [denote_load_eq] at hwp
      cases hda : denoteArg (vsLocal ++ pushTup ivs vsOuter) a with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some va =>
        rw [hda] at hwp; dsimp only [wp] at hwp
        obtain ⟨v, hlv, hk⟩ := hwp
        have hStep : ∀ (is64 : Bool) (addr : AddrSpec),
            t = (if is64 then i64 else i32) →
            matchAddr is32 (if is64 then 3 else 2) (argToSym is32 (numIVs isTwo) env a) =
              some addr →
            matchCopyTail is32 isTwo (env.push (.loaded is64 addr)) acc none k =
              some (streams, pOut) →
            Step1Ok _ isTwo ivs m0 cAll ∧
            JLoop (ivTupAdd _ isTwo ivs (BitVec.ofNat _ 1))
              (applyCopyPoisonBytes _ isTwo ivs m0 cAll pOut m0) := by
          intro is64 addr htEq hma hm'
          subst htEq
          obtain ⟨sb, so, hev, hptr⟩ := matchAddr_correct (argToSym_correct henv a hda) hma
          have hnb : (if is64 then i64 else i32) ≠ .bool := by cases is64 <;> decide
          have hsz : (if is64 then i64 else i32).size = 8 * (if is64 then i64 else i32).bytes := by
            cases is64 <;> decide
          obtain ⟨bs, hlb, hlen, hstEq⟩ := loadVal_nonBool_spec hnb hsz hlv
          have heb : (if is64 then i64 else i32).bytes = (if is64 then 8 else 4) := by
            cases is64 <;> rfl
          have hloaded : SymValOk vsOuter is32 isTwo ivs m0 (stepDstRanges _ isTwo ivs cAll)
              (.loaded is64 addr) ⟨if is64 then i64 else i32, v⟩ := by
            refine ⟨sb, so, v, hev, rfl, fun hdisj => ?_⟩
            have hlb0 : m0.loadBytes
                (sb + ((ivTupVal64 (if is32 then 32 else 64) isTwo ivs addr.ivIdx + so) <<<
                  (if is64 then 3 else 2))) (if is64 then 8 else 4) = some bs := by
              rw [← loadBytes_eq_of_agreesOutside (hagr rfl) hdisj, ← hptr, ← heb]; exact hlb
            exact ⟨bs, hlb0, heb ▸ hlen, hstEq⟩
          exact matchCopyTail_spec hAllDisj (symEnvMatch_push1 henv hloaded) hcAll hcAcc hpre
            hmEq hagr hdom hokAcc hm' hk
        by_cases ht32 : (t == i32) = true
        · simp only [ht32, ↓reduceIte] at hm
          cases hma : matchAddr is32 2 (argToSym is32 (numIVs isTwo) env a) with
          | none => rw [hma] at hm; cases hm
          | some addr => rw [hma] at hm; exact hStep false addr (beq_iff_eq.mp ht32) hma hm
        · simp only [ht32, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases ht64 : (t == i64) = true
          · simp only [ht64, ↓reduceIte] at hm
            cases hma : matchAddr is32 3 (argToSym is32 (numIVs isTwo) env a) with
            | none => rw [hma] at hm; cases hm
            | some addr => rw [hma] at hm; exact hStep true addr (beq_iff_eq.mp ht64) hma hm
          · simp only [ht64, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
  | vsLocal, env, acc, cAcc, pIn, .store (t := t) v a k, streams, m,
      henv, hcAll, hcAcc, hpre, hmEq, hagr, hdom, hokAcc, hm, hwp => by
    unfold matchCopyTail at hm; dsimp only at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      have hpNone : pIn = none := by
        cases pIn with | none => rfl | some _ => exact absurd rfl hpoi
      subst hpNone
      have hmEq0 : m = applyCopyBytes _ isTwo ivs m0 cAcc m0 := by
        cases cAcc with | nil => exact hmEq | cons _ tl => cases tl <;> exact hmEq
      cases hv : argToSym is32 (numIVs isTwo) env v with
      | loaded is64 srcAddr =>
        rw [hv] at hm; dsimp only at hm
        by_cases hlen : acc.length ≥ 4
        · simp only [hlen, ↓reduceIte] at hm; cases hm
        · simp only [hlen, ↓reduceIte] at hm
          by_cases ht : (t == if is64 then i64 else i32) = true
          · simp only [ht, ↓reduceIte] at hm
            have htEq : t = (if is64 then i64 else i32) := beq_iff_eq.mp ht
            cases hma : matchAddr is32 (if is64 then 3 else
              2) (argToSym is32 (numIVs isTwo) env a) with
            | none => rw [hma] at hm; cases hm
            | some dstAddr =>
              rw [hma] at hm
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
                  have hvOk := argToSym_correct henv v hdv
                  rw [hv] at hvOk
                  rcases hvOk with ⟨sb, so, val, hsrcEv, hvEq, hloadImp⟩
                  obtain ⟨db, doff, hdstEv, hdstPtr⟩ :=
                    matchAddr_correct (argToSym_correct henv a hda) hma
                  let st : CopyStream := { is64, src := srcAddr, dst := dstAddr }
                  let cst : ConcCopyStream :=
                    { is64, srcBase := sb, srcOff := so, srcIvIdx := srcAddr.ivIdx,
                      dstBase := db, dstOff := doff, dstIvIdx := dstAddr.ivIdx }
                  have hcstEv : evalCopyStream vsOuter st = some cst := by
                    simp [evalCopyStream, st, cst, hsrcEv, hdstEv]
                  have hcAcc' : evalCopyStreams vsOuter (st :: acc).reverse =
                      some (cAcc ++ [cst]) := by
                    rw [List.reverse_cons]
                    exact evalCopyStreams_append_singleton hcAcc hcstEv
                  have hPref : ∃ cTail', cAll = (cAcc ++ [cst]) ++ cTail' := by
                    obtain ⟨tail', htail'⟩ := (matchCopyTail_prefix hm).1
                    rw [htail'] at hcAll
                    obtain ⟨cA', cR', hA', _, hEq'⟩ := evalCopyStreams_append_inv hcAll
                    rw [hcAcc'] at hA'; cases hA'
                    exact ⟨cR', hEq'⟩
                  have hcstIn : cst ∈ cAll := by
                    obtain ⟨cT, hcT⟩ := hPref; rw [hcT]; simp
                  have hdisjCst := hAllDisj cst hcstIn
                  obtain ⟨bs, hlb0, hlenBs, hstMem⟩ := hloadImp hdisjCst
                  have hlb0' : m0.loadBytes (cst.srcPtr (if is32 then 32 else 64) isTwo ivs)
                      cst.elemBytes = some bs := hlb0
                  have hlenBs' : bs.length = cst.elemBytes := hlenBs
                  have hvvEq : storeMem m t va.val vv.val =
                      m.storeBytes (cst.dstPtr _ isTwo ivs) bs := by
                    subst htEq
                    have hvVal : vv.val = val := sigma_val_eq hvEq
                    rw [hvVal, hstMem, hdstPtr]; rfl
                  have hdstIn : (cst.dstPtr _ isTwo ivs,
                      bs.length) ∈ stepDstRanges _ isTwo ivs cAll := by
                    rw [hlenBs']
                    exact List.mem_map.mpr ⟨cst, hcstIn, rfl⟩
                  have hStOk0 : ∀ j < cst.elemBytes,
                      (m0.get? (cst.dstPtr _ isTwo ivs + BitVec.ofNat 64 j)).isSome = true := by
                    rw [storeOk_of_dom hdom, storeOk_iff_forall_mem] at hStOk
                    intro j hj
                    have htb : t.bytes = cst.elemBytes := by subst htEq; cases is64 <;> rfl
                    have hdstEq : cst.dstPtr (if is32 then 32 else 64) isTwo ivs = va.val :=
                      hdstPtr.symm
                    rw [hdstEq]
                    exact hStOk j (htb ▸ hj)
                  have hdom' : ∀ q, ((storeMem m t va.val vv.val).get? q).isSome =
                      (m0.get? q).isSome := by
                    intro q; rw [hvvEq, storeBytes_preserves_dom m _ bs (fun j hj => by
                      rw [hdom]; exact hStOk0 j (hlenBs' ▸ hj)), hdom]
                  have hagr' : MemAgreesOutside (stepDstRanges _ isTwo ivs cAll) m0 (storeMem m t
                      va.val vv.val) := by
                    rw [hvvEq]; exact memAgreesOutside_storeBytes (hagr rfl) hdstIn
                  have hmEq' : storeMem m t va.val vv.val =
                      applyCopyPoisonBytes _ isTwo ivs m0 (cAcc ++ [cst]) none m0 := by
                    rw [applyCopyPoisonBytes_none, applyCopyBytes_append, ← hmEq0, hvvEq]
                    dsimp only [applyCopyBytes]; rw [hlb0']
                  have hokAcc' : Step1Ok _ isTwo ivs m0 (cAcc ++ [cst]) := by
                    intro s hs; rw [List.mem_append, List.mem_singleton] at hs
                    rcases hs with h1 | rfl
                    · exact hokAcc s h1
                    · exact ⟨by rw [hlb0']; rfl, hStOk0⟩
                  exact matchCopyTail_spec hAllDisj henv hcAll hcAcc' hPref hmEq' (fun _ => hagr')
                    hdom' hokAcc' hm hk
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | const32 c =>
        rw [hv] at hm; dsimp only at hm
        by_cases ht : (t == i32) = true
        · simp only [ht, ↓reduceIte] at hm
          have htEq : t = i32 := beq_iff_eq.mp ht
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
                  · simp only [hp, ↓reduceIte] at hm
                    have hpEq : pAddr = st.src := beq_iff_eq.mp hp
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
                        have hvOk := argToSym_correct henv v hdv
                        rw [hv] at hvOk
                        obtain ⟨pb, po, hpEv, hpPtr⟩ :=
                          matchAddr_correct (argToSym_correct henv a hda) hma
                        simp only [List.reverse_singleton, evalCopyStreams,
                          Option.bind_eq_bind] at hcAcc
                        cases hcs : evalCopyStream vsOuter st with
                        | none => simp [hcs] at hcAcc
                        | some cst =>
                          rw [hcs] at hcAcc
                          simp only [Option.bind_some, Option.some.injEq] at hcAcc; subst hcAcc
                          dsimp only [evalCopyStream] at hcs; rw [← hpEq, hpEv] at hcs
                          simp only [Option.bind_eq_bind, Option.bind_some] at hcs
                          cases hds : evalAddrSpec vsOuter st.dst with
                          | none => simp [hds] at hcs
                          | some dpair =>
                            rw [hds] at hcs; simp only [Option.bind_some, Option.some.injEq] at hcs
                            have hCstSrc : cst.srcPtr (if is32 then 32 else 64) isTwo ivs =
                                va.val := by
                              subst hcs; dsimp only [ConcCopyStream.srcPtr, ConcCopyStream.shift]
                              rw [hisF]; exact hpPtr.symm
                            have hStoreEq : storeMem m t va.val vv.val =
                                m.storeBytes (cst.srcPtr (if is32 then 32 else 64) isTwo ivs)
                                  (u32Bytes c) := by
                              subst htEq; rw [sigma_val_eq hvOk, hCstSrc, storeMem_i32_eq_u32Bytes]
                            have hdom' : ∀ q, ((storeMem m t va.val vv.val).get? q).isSome =
                                (m0.get? q).isSome := fun q => by
                              rw [hStoreEq, storeBytes_preserves_dom m _ (u32Bytes c)
                                (fun j hj => by
                                  rw [hCstSrc]; rw [storeOk_iff_forall_mem] at hStOk
                                  have htb : t.bytes = 4 := by subst htEq; rfl
                                  rw [u32Bytes_length] at hj; exact hStOk j (htb.symm ▸ hj)),
                                hdom]
                            have hmEq' : storeMem m t va.val vv.val =
                                applyCopyPoisonBytes _ isTwo ivs m0 [cst] (some c) m0 := by
                              dsimp only [applyCopyPoisonBytes]; rw [hStoreEq, ← hmEq0]
                            exact matchCopyTail_spec hAllDisj henv hcAll
                              (by simp [evalCopyStreams, evalCopyStream, ← hpEq, hpEv, hds, ← hcs])
                              hpre hmEq' (fun h => by cases h) hdom' hokAcc hm hk
                  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
              · simp only [his, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | _ => rw [hv] at hm; cases hm
  | vsLocal, env, acc, cAcc, pIn, .jump j args, streams, m,
      henv, hcAll, hcAcc, _, hmEq, _, _, hokAcc, hm, hwp => by
    cases j with
    | zero =>
      unfold matchCopyTail at hm
      by_cases hemp : acc.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hm; cases hm
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hinc : checkJump0Inc is32 isTwo env args = true
        · simp only [hinc, ↓reduceIte] at hm; cases hm
          rw [hcAll] at hcAcc; cases hcAcc; rw [denote_jump_eq] at hwp
          cases hda : denoteArgs (vsLocal ++ pushTup ivs vsOuter) args with
          | none =>
            rw [hda] at hwp
            cases hl : lookupL (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter) _ 0 <;>
              (rw [hl] at hwp; exact False.elim (wp_hlt_false hwp))
          | some vargs =>
            rw [hda] at hwp
            obtain ⟨hts, hvals⟩ := checkJump0Inc_correct henv args vargs hda hinc
            subst hts
            have hL0 : lookupL (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)
                (ivSig (if is32 then 32 else 64) isTwo) 0 = some JLoop := by
              dsimp only [lookupL, listGet?]; exact castListTy_self _ _
            rw [hL0] at hwp; dsimp only [wp] at hwp; dsimp only at hvals
            rw [hvals, hmEq] at hwp; exact ⟨hokAcc, hwp⟩
        · simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
    | succ _ => unfold matchCopyTail at hm; cases hm
  | _, _, _, _, _, .call .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .jnz .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .ret _, _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .exit .., _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .hlt, _, _, _, _, _, _, _, _, _, _, hm, _
  | _, _, _, _, _, .group .., _, _, _, _, _, _, _, _, _, _, hm, _ => by
    dsimp only [matchCopyTail] at hm; cases hm

/-- Main scalar-body step extraction: given `wp` of a matched copy-loop body at `ivs` with
`cond(iv_c, bnd) = true` and `src ⊥ dst` disjointness for `cAll`, extracts `Step1Ok` and
`JLoop (ivs + 1) (applyCopyPoisonBytes ... cAll poison? m0 m0)`. -/
public theorem matchCopyBody_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx : Nat}
    {JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))} {bndA : Arg Val (.bits (if is32 then 32 else
      64))}
    {m0 : Mem 64} {cAll : List ConcCopyStream} {poison? : Option (BitVec 32)}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hCond : (if isLt then decide (ivTupVal _ isTwo ivs ivIdx < bndA.val)
              else decide (ivTupVal _ isTwo ivs ivIdx ≤ bndA.val)) = true)
    (hAllDisj : ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges (if is32 then 32 else 64) isTwo ivs cAll)
      (s.srcPtr (if is32 then 32 else 64) isTwo ivs) s.elemBytes) :
    ∀ {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
      {tf : TFlat rs} {streams : List CopyStream},
      SymEnvMatch vsOuter is32 isTwo ivs m0 (stepDstRanges _ isTwo ivs cAll) vsLocal env →
      evalCopyStreams vsOuter streams = some cAll →
      matchCopyBody is32 isTwo env tf = some (mkCopyBound is32 isLt ivIdx bnd, streams, poison?) →
      wp Γ Q X (denote Val Cont tf (vsLocal ++ pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m0 →
      Step1Ok _ isTwo ivs m0 cAll ∧
      JLoop (ivTupAdd _ isTwo ivs (BitVec.ofNat _ 1))
        (applyCopyPoisonBytes _ isTwo ivs m0 cAll poison? m0)
  | vsLocal, env, .let_ (ts := ts) op k, streams, henv, hcAll, hm, hwp => by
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
  | vsLocal, env, .jnz c t e, streams, henv, hcAll, hm, hwp => by
    dsimp only [matchCopyBody] at hm; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg (vsLocal ++ pushTup ivs vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some vc =>
      rw [hdc] at hwp; dsimp only [wp] at hwp
      cases hcSym : argToSym is32 (numIVs isTwo) env c with
      | cmpU32 isLt' ivIdx' b' =>
        rw [hcSym] at hm; dsimp only at hm
        by_cases hcondB : (is32 && decide (ivIdx' < numIVs isTwo)) = true
        · simp only [hcondB, ↓reduceIte] at hm
          have hisT : is32 = true := (Bool.and_eq_true_iff.mp hcondB).1; subst hisT
          rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, htail, heq⟩; cases heq
          rw [(argToSym_cmpU32_wp henv hdc hcSym hBnd).trans hCond] at hwp
          exact matchCopyTail_spec hAllDisj henv hcAll rfl ⟨cAll, rfl⟩ rfl
            (fun _ _ _ => rfl) (fun _ => rfl) (fun _ h => by cases h) htail (hwp.1 rfl)
        · simp only [hcondB, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | cmpU64 isLt' ivIdx' b' =>
        rw [hcSym] at hm; dsimp only at hm
        by_cases hcondB : (!is32 && decide (ivIdx' < numIVs isTwo)) = true
        · simp only [hcondB, ↓reduceIte] at hm
          have hisF : is32 = false := by
            have := (Bool.and_eq_true_iff.mp hcondB).1; cases is32 <;> simp_all
          subst hisF
          rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, htail, heq⟩; cases heq
          rw [(argToSym_cmpU64_wp henv hdc hcSym hBnd).trans hCond] at hwp
          exact matchCopyTail_spec hAllDisj henv hcAll rfl ⟨cAll, rfl⟩ rfl
            (fun _ _ _ => rfl) (fun _ => rfl) (fun _ h => by cases h) htail (hwp.1 rfl)
        · simp only [hcondB, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | _ => rw [hcSym] at hm; cases hm
  | _, _, .load .., _, _, _, hm, _ | _, _, .store .., _, _, _, hm, _
  | _, _, .call .., _, _, _, hm, _ | _, _, .jump .., _, _, _, hm, _
  | _, _, .ret _, _, _, _, hm, _ | _, _, .exit .., _, _, _, hm, _ | _, _, .hlt, _, _, _, hm, _
  | _, _, .group .., _, _, _, hm, _ => by dsimp only [matchCopyBody] at hm; cases hm

/-! ## Section 5: `widenFillVec16Single` & `copyWidenTF` WF Preservation -/

public theorem matchAddImm64_ts {targetIdx : Nat} {targetOff : BitVec 64} {ts : List Ty}
    {op : Op K ts} (h : matchAddImm64 targetIdx targetOff op = true) : ts = [i64] := by
  rcases op with ⟨code, args⟩
  cases code with
  | add t =>
    dsimp only [matchAddImm64] at h
    by_cases ht : t = i64
    · exact ht ▸ rfl
    · rw [dite_eq_right ht] at h; cases h
  | _ => dsimp only [matchAddImm64] at h; cases h

private theorem checkArg_var_iff {G : List Ty} {t : Ty} {idx : Nat} :
    checkArg G t (.var idx) = true ↔ listGet? G idx = some t := by
  dsimp only [checkArg]
  cases h : listGet? G idx with
  | none => simp
  | some ty => cases hdec : tyDecEq ty t <;> simp_all

private theorem listGet?_append_lt {α : Type} :
    ∀ (l1 l2 : List α) (i : Nat), i < l1.length → listGet? (l1 ++ l2) i = listGet? l1 i
  | [], _, _, hi => by simp at hi
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, l2, i + 1, hi =>
    listGet?_append_lt xs l2 i (by simp only [List.length_cons] at hi; omega)

public theorem matchStepTail_eq_some {rs : List Ty} {w iIdx : Nat} {step : BitVec w} {tf : TFlat rs}
    (hm : matchStepTail w tf = some (iIdx, step)) :
    tf = .let_ (op2 (.add (.bits w)) (.var iIdx) (.imm step))
      (.jump (ts := [.bits w]) 0 (.var 0, ())) ∨
    tf = .let_ (op2 (.add (.bits w)) (.imm step) (.var iIdx))
      (.jump (ts := [.bits w]) 0 (.var 0, ())) := by
  cases tf with
  | let_ op k =>
    rename_i ts1
    cases ts1 with
    | nil => change none = _ at hm; cases hm
    | cons t1 tl1 => cases tl1 with
      | cons _ _ => change none = _ at hm; cases hm
      | nil => cases k with
        | jump j args3 =>
          rename_i ts3
          cases ts3 with
          | nil => change none = _ at hm; cases hm
          | cons t3 tl3 => cases tl3 with
            | cons _ _ => change none = _ at hm; cases hm
            | nil => cases j with
              | succ _ => change none = _ at hm; cases hm
              | zero =>
                rcases args3 with ⟨a3, ⟨⟩⟩
                by_cases hts : (t1 == .bits w && t3 == .bits w) = true
                · cases a3 with
                  | imm _ =>
                    change (if (_ && _) = true then none else none) = _ at hm
                    rw [ite_self] at hm; cases hm
                  | var idx3 => cases idx3 with
                    | succ _ =>
                      change (if (_ && _) = true then none else none) = _ at hm
                      rw [ite_self] at hm; cases hm
                    | zero =>
                      rcases op with ⟨code, args⟩
                      cases code with
                      | add =>
                        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hts
                        rcases hts with ⟨rfl, rfl⟩
                        have hw : (Ty.bits w == Ty.bits w && Ty.bits w == Ty.bits w) = true := by
                          simp only [beq_self_eq_true, Bool.and_self]
                        change (if (Ty.bits w == Ty.bits w && Ty.bits w == Ty.bits w) = true then
                            if ht : Ty.bits w = Ty.bits w then
                              match (ht ▸ args).1, (ht ▸ args).2.1 with
                              | .var iIdx, .imm step => some (iIdx, step)
                              | .imm step, .var iIdx => some (iIdx, step)
                              | _, _ => none
                            else none else none) = some (iIdx, step) at hm
                        rw [ite_eq_left hw, dite_eq_left rfl] at hm
                        rcases args with ⟨a, b, ⟨⟩⟩; cases a <;> cases b <;> dsimp only at hm
                        · cases hm
                        · cases hm; exact Or.inl rfl
                        · cases hm; exact Or.inr rfl
                        · cases hm
                      | _ =>
                        change (if (_ && _) = true then none else none) = _ at hm
                        rw [ite_self] at hm; cases hm
                · change (if (t1 == .bits w && t3 == .bits w) = true then _ else none) = _ at hm
                  rw [ite_eq_right hts] at hm; cases hm
        | _ => change none = _ at hm; cases hm
  | _ => change none = _ at hm; cases hm

private theorem matchStepTail_wf {rs : List Ty} {w iIdx : Nat} {step : BitVec w}
    {G : List Ty} {D : List (List Ty)} {tf : TFlat rs}
    (hwf : tf.wfCheck G D = true) (hm : matchStepTail w tf = some (iIdx, step)) :
    listGet? G iIdx = some (.bits w) := by
  rcases matchStepTail_eq_some hm with rfl | rfl <;>
    (dsimp only [op2] at hwf; rw [wfCheck_let_eq, Bool.and_eq_true, checkArgs_pair_eq,
      Bool.and_eq_true] at hwf)
  · exact checkArg_var_iff.mp hwf.1.1
  · exact checkArg_var_iff.mp hwf.1.2

private theorem matchContigI64Stores_wf {rs : List Ty} {w ptrIdx halfN iIdx : Nat}
    {fill64 : BitVec 64} {step : BitVec w} {D : List (List Ty)} :
    ∀ (k : Nat) (tf : TFlat rs) (GTemps GBase : List Ty),
      1 ≤ k → k ≤ 64 → GTemps.length = k - 1 →
      tf.wfCheck (GTemps ++ GBase) D = true →
      matchContigI64Stores w fill64 ptrIdx k tf = some (halfN, iIdx, step) →
      2 ≤ halfN ∧ halfN ≤ 32 ∧
        (2 * halfN - 1 ≤ iIdx → listGet? GBase (iIdx - (2 * halfN - 1)) = some (.bits w))
  | k, .let_ (ts := ts) op (.store (t := t) v a rest), GTemps, GBase, hk, hk64, hlen, hwf, hm => by
    dsimp only [matchContigI64Stores] at hm
    by_cases ht : t = i64
    · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
      cases v with
      | var _ => cases hm
      | imm c =>
        cases a with
        | imm _ => cases hm
        | var idx =>
          cases idx with
          | succ _ => cases hm
          | zero =>
            have hm' : (if (k < 64 && matchAddImm64 (ptrIdx + (k - 1))
                (BitVec.ofNat 64 (8 * k)) op && (c == fill64)) = true
                then matchContigI64Stores w fill64 ptrIdx (k + 1) rest else none) =
                some (halfN, iIdx, step) := hm
            by_cases hcond : (k < 64 && matchAddImm64 (ptrIdx + (k - 1))
                (BitVec.ofNat 64 (8 * k)) op && (c == fill64)) = true
            · rw [ite_eq_left hcond] at hm'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rw [wfCheck_let_eq, Bool.and_eq_true, wfCheck_store_eq,
                Bool.and_eq_true, Bool.and_eq_true] at hwf
              have hts := matchAddImm64_ts hcond.1.2; subst hts
              exact matchContigI64Stores_wf (k + 1) rest (i64 :: GTemps) GBase
                (by omega) (by omega) (by simp [hlen]; omega) hwf.2.2 hm'
            · rw [ite_eq_right hcond] at hm'; cases hm'
    · rw [dite_eq_right ht] at hm; cases hm
  | k, .let_ (ts := ts) op (.jump (ts := tsJ) j argsJ), GTemps, GBase, hk, hk64, hlen, hwf, hm => by
    dsimp only [matchContigI64Stores] at hm
    by_cases hcond : (4 ≤ k && k % 2 == 0) = true
    · rw [ite_eq_left hcond] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases Option.map_eq_some_iff.mp hm with ⟨⟨iIdx', step'⟩, hst, heq⟩; cases heq
      have hget := matchStepTail_wf hwf hst
      refine ⟨by omega, by omega, fun hge => ?_⟩
      rwa [listGet?_append_drop GTemps GBase iIdx' (by omega),
        show iIdx' - GTemps.length = iIdx' - (2 * (k / 2) - 1) by omega] at hget
    · rw [ite_eq_right hcond] at hm; cases hm
  | k, .let_ _ (.let_ ..), _, _, _, _, _, _, hm | k, .let_ _ (.load ..), _, _, _, _, _, _, hm
  | k, .let_ _ (.call ..), _, _, _, _, _, _, hm | k, .let_ _ (.roAddr ..), _, _, _, _, _, _, hm
  | k, .let_ _ (.callTable ..), _, _, _, _, _, _, hm
  | k, .let_ _ (.stackalloc ..), _, _, _, _, _, _, hm
  | k, .let_ _ (.jnz ..), _, _, _, _, _, _, hm | k, .let_ _ (.ret ..), _, _, _, _, _, _, hm
  | k, .let_ _ (.exit ..), _, _, _, _, _, _, hm | k, .let_ _ .hlt, _, _, _, _, _, _, hm
  | k, .let_ _ (.group ..), _, _, _, _, _, _, hm | k, .load .., _, _, _, _, _, _, hm
  | k, .store .., _, _, _, _, _, _, hm | k, .call .., _, _, _, _, _, _, hm
  | k, .callTable .., _, _, _, _, _, _, hm | k, .roAddr .., _, _, _, _, _, _, hm
  | k, .stackalloc .., _, _, _, _, _, _, hm | k, .jnz .., _, _, _, _, _, _, hm
  | k, .jump .., _, _, _, _, _, _, hm | k, .ret .., _, _, _, _, _, _, hm
  | k, .exit .., _, _, _, _, _, _, hm | k, .hlt, _, _, _, _, _, _, hm
  | k, .group .., _, _, _, _, _, _, hm => by
    dsimp only [matchContigI64Stores] at hm
    by_cases hcond : (4 ≤ k && k % 2 == 0) = true
    · rw [ite_eq_left hcond] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _⟩, hst, _⟩
      rcases matchStepTail_eq_some hst with h | h <;> cases h
    · rw [ite_eq_right hcond] at hm; cases hm

private theorem wfCheck_mkV4i32StoreChainGo {rs : List Ty} {D : List (List Ty)}
    (vfill0 ptr0 : Nat) :
    ∀ (m r : Nat) (tail : TFlat rs) (G : List Ty),
      1 ≤ m → listGet? G (ptr0 + (m - 1)) = some i64 →
      listGet? G (vfill0 + (m - 1)) = some v4i32 →
      (∀ GAdd : List Ty, GAdd.length = r → tail.wfCheck (GAdd ++ G) D = true) →
      (mkV4i32StoreChainGo vfill0 ptr0 m r tail).wfCheck G D = true
  | _, 0, _, _, _, _, _, htail => htail [] rfl
  | m, r + 1, tail, G, hm, hp, hv, htail => by
    dsimp only [mkV4i32StoreChainGo, op2]
    rw [wfCheck_let_eq, Bool.and_eq_true, checkArgs_pair_eq, Bool.and_eq_true,
      wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨checkArg_var_iff.mpr hp, rfl⟩,
      ⟨⟨checkArg_var_iff.mpr (by rwa [pushTypes_cons_eq, pushTypes_nil_eq,
          show vfill0 + m = (vfill0 + (m - 1)) + 1 by omega]), rfl⟩,
        wfCheck_mkV4i32StoreChainGo vfill0 ptr0 (m + 1) r tail (i64 :: G) (by omega)
          (by rw [show ptr0 + (m + 1 - 1) = (ptr0 + (m - 1)) + 1 by omega]; exact hp)
          (by rw [show vfill0 + (m + 1 - 1) = (vfill0 + (m - 1)) + 1 by omega]; exact hv)
          fun GAdd hlen => by
            have h := htail (GAdd ++ [i64]) (by simp [hlen]); rwa [List.append_assoc] at h⟩⟩

private theorem wfCheck_mkV4i32StoreChain {rs : List Ty} {D : List (List Ty)}
    {vfill0 ptr0 halfN : Nat} {tail : TFlat rs} {G : List Ty}
    (hPos : 1 ≤ halfN) (hp : listGet? G ptr0 = some i64) (hv : listGet? G vfill0 = some v4i32)
    (htail : ∀ GAdd : List Ty, GAdd.length = halfN - 1 → tail.wfCheck (GAdd ++ G) D = true) :
    (mkV4i32StoreChain vfill0 ptr0 halfN tail).wfCheck G D = true := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : halfN ≠ 0)
  dsimp only [mkV4i32StoreChain]; rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨checkArg_var_iff.mpr hv, checkArg_var_iff.mpr hp⟩,
    wfCheck_mkV4i32StoreChainGo vfill0 ptr0 1 r tail G (by omega)
      (by simpa using hp) (by simpa using hv) (by simpa using htail)⟩

private theorem wfCheck_buildFillVec16Prefix {rs : List Ty} {w hdrDepth : Nat}
    {sp : FillVec16Spec} {GExtra GOuter : List Ty} {D : List (List Ty)} :
    ∀ (t : TFlat rs) (GLocal : List Ty) (preDepth : Nat),
      GLocal.length = 1 + hdrDepth + preDepth → listGet? GExtra 0 = some v4i32 →
      t.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      sp.w = w ∧ sp.hdrDepth = hdrDepth ∧
        (buildFillVec16Prefix sp GExtra.length GLocal.length t).wfCheck
          (GLocal ++ (GExtra ++ GOuter)) ([.bits w] :: D) = true
  | .let_ (ts := ts) op k, GLocal, preDepth, hlen, hv0, hwf, hm => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm; rw [wfCheck_let_eq, Bool.and_eq_true] at hwf
      dsimp only [buildFillVec16Prefix]
      have hsub := wfCheck_buildFillVec16Prefix k (pushTypes ts GLocal) (preDepth + ts.length)
        (by rw [pushTypes_length]; omega) hv0 (by rw [← pushTypes_append]; exact hwf.2) hm
      refine ⟨hsub.1, hsub.2.1, ?_⟩
      rw [wfCheck_let_eq, Bool.and_eq_true, pushTypes_append,
        show GLocal.length + ts.length = (pushTypes ts GLocal).length by
          rw [pushTypes_length, Nat.add_comm]]
      exact ⟨by rw [checkArgs_shiftTupAbove]; exact hwf.1, hsub.2.2⟩
    · rw [ite_eq_right hpure] at hm; cases hm
  | .store (t := t0) v a rest, GLocal, preDepth, hlen, hv0, hwf, hm => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases ht : t0 = i64
    · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
      cases v with
      | var _ => cases hm
      | imm fill64 =>
        cases a with
        | imm _ => cases hm
        | var ptrIdx =>
          dsimp only at hm
          by_cases hptr : ptrIdx < 1 + hdrDepth + preDepth
          · dsimp only [K] at hptr
            rw [ite_eq_left hptr] at hm
            cases hmc : matchContigI64Stores w fill64 ptrIdx 1 rest with
            | none => rw [hmc] at hm; cases hm
            | some r =>
              rcases r with ⟨halfN, iIdx, step⟩; rw [hmc] at hm; dsimp only at hm
              by_cases hiBnd : (2 * halfN - 1 ≤ iIdx &&
                  iIdx < 2 * halfN - 1 + preDepth + hdrDepth + 1) = true
              · rw [ite_eq_left hiBnd] at hm; cases hm
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hiBnd
                rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
                have hptrGet : listGet? GLocal ptrIdx = some i64 := by
                  have hg := checkArg_var_iff.mp hwf.1.2
                  rwa [listGet?_append_lt GLocal GOuter ptrIdx (by omega)] at hg
                have hmcWf := matchContigI64Stores_wf 1 rest [] (GLocal ++ GOuter)
                  (by omega) (by omega) rfl hwf.2 hmc
                have h2 := hmcWf.1
                have hiGet : listGet? GLocal (iIdx - (2 * halfN - 1)) = some (.bits w) := by
                  have hg := hmcWf.2.2 hiBnd.1
                  rwa [listGet?_append_lt GLocal GOuter _ (by omega)] at hg
                refine ⟨rfl, rfl, ?_⟩; dsimp only [buildFillVec16Prefix]
                refine wfCheck_mkV4i32StoreChain (by omega)
                  (by rw [listGet?_append_lt GLocal _ ptrIdx (by omega)]; exact hptrGet) ?_ ?_
                · rw [listGet?_append_drop GLocal _ GLocal.length (Nat.le_refl _), Nat.sub_self,
                    listGet?_append_lt GExtra GOuter 0 (by cases GExtra with
                      | nil => cases hv0 | cons _ _ => exact Nat.succ_pos _)]; exact hv0
                · intro GAdd hAdd; dsimp only [op2]
                  rw [wfCheck_let_eq, Bool.and_eq_true, checkArgs_pair_eq, Bool.and_eq_true,
                    wfCheck_jump_eq, Bool.and_eq_true]
                  refine ⟨⟨by apply checkArg_var_iff.mpr
                              rw [listGet?_append_drop GAdd _ _ (by omega),
                                show iIdx - halfN - GAdd.length = iIdx - (2 * halfN - 1) by omega,
                                listGet?_append_lt GLocal _ _ (by omega)]; exact hiGet, rfl⟩,
                    ⟨by dsimp only [listGet?]; cases listTyDecEq [.bits w] [.bits w] with
                        | isTrue _ => rfl | isFalse h => exact absurd rfl h,
                      by dsimp only [checkArgs]; rw [Bool.and_true]
                         exact checkArg_var_iff.mpr rfl⟩⟩
              · rw [ite_eq_right hiBnd] at hm; cases hm
          · rw [ite_eq_right hptr] at hm; cases hm
    · rw [dite_eq_right ht] at hm; cases hm
  | .load .., _, _, _, _, _, hm | .call .., _, _, _, _, _, hm | .callTable .., _, _, _, _, _, hm
  | .jnz .., _, _, _, _, _, hm | .jump .., _, _, _, _, _, hm | .ret .., _, _, _, _, _, hm
  | .exit .., _, _, _, _, _, hm | .hlt, _, _, _, _, _, hm | .group .., _, _, _, _, _, hm => by
    dsimp only [matchFillVec16Prefix] at hm; cases hm

private theorem wfCheck_buildFillVec16Body {rs : List Ty} {w : Nat}
    {sp : FillVec16Spec} {GExtra GOuter : List Ty} {D : List (List Ty)} :
    ∀ (body : TFlat rs) (GLocal : List Ty) (hdrDepth : Nat),
      GLocal.length = 1 + hdrDepth → listGet? GExtra 0 = some v4i32 →
      body.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Header w hdrDepth body = some sp →
      sp.w = w ∧
        (buildFillVec16Body sp GExtra.length GLocal.length body).wfCheck
          (GLocal ++ (GExtra ++ GOuter)) ([.bits w] :: D) = true
  | .let_ (ts := ts) op k, GLocal, hdrDepth, hlen, hv0, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      rw [wfCheck_let_eq, Bool.and_eq_true] at hwf; dsimp only [buildFillVec16Body]
      have hsub := wfCheck_buildFillVec16Body k (pushTypes ts GLocal) (hdrDepth + ts.length)
        (by rw [pushTypes_length]; omega) hv0 (by rw [← pushTypes_append]; exact hwf.2) hm
      refine ⟨hsub.1, ?_⟩; rw [wfCheck_let_eq, Bool.and_eq_true]
      refine ⟨by rw [checkArgs_shiftTupAbove]; exact hwf.1, ?_⟩
      rw [pushTypes_append, show GLocal.length + ts.length = (pushTypes ts GLocal).length by
        rw [pushTypes_length, Nat.add_comm]]
      exact hsub.2
    · rw [ite_eq_right hpure] at hm; cases hm
  | .jnz c t e, GLocal, hdrDepth, hlen, hv0, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
      have hp := wfCheck_buildFillVec16Prefix t GLocal 0 hlen hv0 hwf.1.2 hm
      dsimp only [buildFillVec16Body]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨hp.1, ⟨⟨by rw [checkArg_shiftArgAbove]; exact hwf.1.1, hp.2.2⟩,
        by rw [wfCheck_shiftTFlat]; exact hwf.2⟩⟩
    · rw [ite_eq_right hcond] at hm; cases hm
  | .load .., _, _, _, _, _, hm | .store .., _, _, _, _, _, hm | .call .., _, _, _, _, _, hm
  | .callTable .., _, _, _, _, _, hm | .jump .., _, _, _, _, _, hm | .ret .., _, _, _, _, _, hm
  | .exit .., _, _, _, _, _, hm | .hlt, _, _, _, _, _, hm | .group .., _, _, _, _, _, hm => by
    dsimp only [matchFillVec16Header] at hm; cases hm

private theorem wfCheck_buildFillVec16EntryPrefix {rs : List Ty} {w hdrDepth : Nat}
    {sp : FillVec16Spec} {initArg : Arg K (.bits sp.w)} {vecBody : TFlat rs}
    {GOuter : List Ty} {D : List (List Ty)} (hspW : sp.w = w)
    (hInit : checkArg GOuter (.bits sp.w) initArg = true)
    (hVec : ∀ GExtra : List Ty, GExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
      listGet? GExtra 0 = some v4i32 →
      vecBody.wfCheck ([.bits sp.w] ++ (GExtra ++ GOuter)) ([.bits sp.w] :: D) = true) :
    ∀ (t : TFlat rs) (GLocal : List Ty) (preDepth : Nat),
      GLocal.length = 1 + hdrDepth + preDepth →
      t.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      (buildFillVec16EntryPrefix sp initArg vecBody (1 + sp.hdrDepth + sp.preDepth + 2) t).wfCheck
        (GLocal ++ GOuter) D = true
  | .let_ (ts := ts) op k, GLocal, preDepth, hlen, hwf, hm => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      rw [wfCheck_let_eq, Bool.and_eq_true] at hwf; dsimp only [buildFillVec16EntryPrefix]
      rw [wfCheck_let_eq, Bool.and_eq_true, pushTypes_append]
      exact ⟨hwf.1, wfCheck_buildFillVec16EntryPrefix hspW hInit hVec k (pushTypes ts GLocal)
        (preDepth + ts.length) (by rw [pushTypes_length]; omega)
        (by rw [← pushTypes_append]; exact hwf.2) hm⟩
    · rw [ite_eq_right hpure] at hm; cases hm
  | .store (t := t0) v a rest, GLocal, preDepth, hlen, hwf, hm => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases ht : t0 = i64
    · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
      cases v with
      | var _ => cases hm
      | imm fill64 =>
        cases a with
        | imm _ => cases hm
        | var ptrIdx =>
          dsimp only at hm
          by_cases hptr : ptrIdx < 1 + hdrDepth + preDepth
          · dsimp only [K] at hptr
            rw [ite_eq_left hptr] at hm
            cases hmc : matchContigI64Stores w fill64 ptrIdx 1 rest with
            | none => rw [hmc] at hm; cases hm
            | some r =>
              rcases r with ⟨halfN, iIdx, step⟩; rw [hmc] at hm; dsimp only at hm
              by_cases hiBnd : (2 * halfN - 1 ≤ iIdx &&
                  iIdx < 2 * halfN - 1 + preDepth + hdrDepth + 1) = true
              · rw [ite_eq_left hiBnd] at hm; cases hm
                rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
                have hptrOk : checkArg (GLocal ++ GOuter) i64 (.var ptrIdx) = true := hwf.1.2
                dsimp only [buildFillVec16EntryPrefix, op2]
                rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true, wfCheck_let_eq,
                  Bool.and_eq_true, checkArgs_pair_eq, Bool.and_eq_true, wfCheck_store_eq,
                  Bool.and_eq_true, Bool.and_eq_true, wfCheck_load_eq, Bool.and_eq_true,
                  wfCheck_group_eq, Bool.and_eq_true, wfCheckB_cons_eq, wfCheckB_nil_eq,
                  Bool.and_true, wfCheck_jump_eq, Bool.and_eq_true]
                let GExtra := v4i32 :: i64 :: GLocal
                have hExtraLen : GExtra.length = 1 + hdrDepth + preDepth + 2 := by
                  simp [GExtra, hlen]
                refine ⟨⟨rfl, hptrOk⟩, ⟨⟨hptrOk, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨hptrOk,
                  ⟨hVec GExtra hExtraLen rfl,
                    ⟨by dsimp only [pushTypes, listGet?]; cases listTyDecEq [.bits w] [.bits w] with
                        | isTrue _ => rfl | isFalse h => exact absurd rfl h,
                      by dsimp only [checkArgs]; rw [Bool.and_true]
                         change checkArg (GExtra ++ GOuter) (.bits w)
                           (tArgShift (1 + hdrDepth + preDepth + 2) initArg) = true
                         rw [← hExtraLen, wfCheck_tArgShift]; exact hInit⟩⟩⟩⟩⟩⟩
              · rw [ite_eq_right hiBnd] at hm; cases hm
          · rw [ite_eq_right hptr] at hm; cases hm
    · rw [dite_eq_right ht] at hm; cases hm
  | .load .., _, _, _, _, hm | .call .., _, _, _, _, hm | .callTable .., _, _, _, _, hm
  | .jnz .., _, _, _, _, hm | .jump .., _, _, _, _, hm | .ret .., _, _, _, _, hm
  | .exit .., _, _, _, _, hm | .hlt, _, _, _, _, hm | .group .., _, _, _, _, hm => by
    dsimp only [matchFillVec16Prefix] at hm; cases hm

private theorem wfCheck_buildFillVec16Entry {rs : List Ty} {w : Nat}
    {sp : FillVec16Spec} {initArg : Arg K (.bits sp.w)} {vecBody : TFlat rs}
    {GOuter : List Ty} {D : List (List Ty)} (hspW : sp.w = w)
    (hInit : checkArg GOuter (.bits sp.w) initArg = true)
    (hVec : ∀ GExtra : List Ty, GExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
      listGet? GExtra 0 = some v4i32 →
      vecBody.wfCheck ([.bits sp.w] ++ (GExtra ++ GOuter)) ([.bits sp.w] :: D) = true) :
    ∀ (body : TFlat rs) (GLocal : List Ty) (hdrDepth : Nat),
      GLocal.length = 1 + hdrDepth →
      body.wfCheck (GLocal ++ GOuter) ([.bits w] :: D) = true →
      matchFillVec16Header w hdrDepth body = some sp →
      (buildFillVec16Entry sp initArg vecBody (1 + sp.hdrDepth + sp.preDepth + 2) body).wfCheck
        (GLocal ++ GOuter) D = true
  | .let_ (ts := ts) op k, GLocal, hdrDepth, hlen, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      rw [wfCheck_let_eq, Bool.and_eq_true] at hwf; dsimp only [buildFillVec16Entry]
      rw [wfCheck_let_eq, Bool.and_eq_true, pushTypes_append]
      exact ⟨hwf.1, wfCheck_buildFillVec16Entry hspW hInit hVec k (pushTypes ts GLocal)
        (hdrDepth + ts.length) (by rw [pushTypes_length]; omega)
        (by rw [← pushTypes_append]; exact hwf.2) hm⟩
    · rw [ite_eq_right hpure] at hm; cases hm
  | .jnz c t e, GLocal, hdrDepth, hlen, hwf, hm => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
      dsimp only [buildFillVec16Entry]; rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hwf.1.1, wfCheck_buildFillVec16EntryPrefix hspW hInit hVec t GLocal 0 hlen
        hwf.1.2 hm⟩, ?_⟩
      have hu := wfCheck_unshiftLabelsTFlat (GLocal ++ GOuter) [.bits w] [] D e hcond.1
      simpa using hu.trans hwf.2
    · rw [ite_eq_right hcond] at hm; cases hm
  | .load .., _, _, _, _, hm | .store .., _, _, _, _, hm | .call .., _, _, _, _, hm
  | .callTable .., _, _, _, _, hm | .jump .., _, _, _, _, hm | .ret .., _, _, _, _, hm
  | .exit .., _, _, _, _, hm | .hlt, _, _, _, _, hm
  | .group .., _, _, _, _, hm => by dsimp only [matchFillVec16Header] at hm; cases hm

public theorem wfCheck_widenFillVec16Single {cfg : CopyWidenConfig} {rs : List Ty}
    {ts0 : List Ty} {body k g : TFlat rs} {G : List Ty} {D : List (List Ty)}
    (hwfB : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hwfK : k.wfCheck G (ts0 :: D) = true)
    (h : widenFillVec16Single cfg ts0 body k = some g) :
    g.wfCheck G D = true := by
  obtain ⟨sp, initArg, rfl, rfl, hm, rfl⟩ := widenFillVec16Single_eq_some h
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwfK
  have hInit : checkArg G (.bits sp.w) initArg = true := by
    dsimp only [checkArgs] at hwfK; exact (Bool.and_eq_true _ _ |>.mp hwfK.2).1
  have hVec : ∀ GExtra : List Ty, GExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
      listGet? GExtra 0 = some v4i32 →
      (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body).wfCheck
        ([.bits sp.w] ++ (GExtra ++ G)) ([.bits sp.w] :: D) = true := fun GExtra hlen hv0 => by
    have hb := wfCheck_buildFillVec16Body (GExtra := GExtra) (GOuter := G) (D := D)
      body [.bits sp.w] 0 rfl hv0 hwfB hm
    rw [← hlen]; exact hb.2
  exact wfCheck_letBindTup (ts := [.bits sp.w]) (initArg, ()) [] G _ hwfK.2
    (wfCheck_buildFillVec16Entry (GOuter := G) (D := D) rfl hInit hVec body [.bits sp.w] 0 rfl
      hwfB hm)

end CopyWiden

end LeanQbe.T
