/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.PathEntryHelpers`: Shared Framing & Pure Helpers for Entry WP Proofs

Pure (`<= std3`, zero C0 stepping) framing, slab-splitting, row-splitting, pool-validity, and
cardinality-path helpers shared by `Proofs/L0Card/SolveBytes.lean` and
`Proofs/L0Card/PathEntry.lean`:
1. Byte/word framing (`OpaqueFrame`, `wp_with_mem`, `bytes_split_at`, `bytes_to_array64_of_mod8`,
   `split_work_hdr64`, `split_work_tmp_prob`, `rejoin_work_tmp_prob`, `split_cfg_hdr4`).
2. `BwenProb` / `BwenL0CardState` struct & layout helpers (`bwenProbStruct_ofWords`,
   `unifiedProb_eq_of_fields`, `parsedProbLayout_lens`, `cardStateMem_split_cert`,
   `l0CardPtEq_trans`).
3. Slot/row `array64` splitters & unified bidirectional work-slab split
   (`l0_card_work_slab_split`, `l0_card_slab_offs_eq`).
4. Pool-insert & cardinality-path preservation lemmas (`finCount_range_*`,
   `pool_valid_of_insert_case`, `decodeCardMode_path_step`,
   `unifiedL0_topm_valid_singleton_of_optAt`, `path_step_preserve_certified`,
   `path_warm_prev_valid`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bv_sub1_toNat
  nat_le_pow64_of_pow60 nat_lt_pow64_of_pow60)

/-! ## 1. Byte/Word Framing & Buffer Splitters -/

private theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
private theorem n_le_align8 (x : Nat) : x ≤ bwenAlign8 x := by
  have h1 := Nat.div_add_mod (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)
private theorem n_mul8_lt64 {x : Nat} (h : x < 2 ^ 58) : 8 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem take_drop_len {α : Type} {xs : List α} {d k : Nat} (h : d + k ≤ xs.length) :
    ((xs.drop d).take k).length = k :=
  List.length_take_of_le (List.length_drop ▸ Nat.le_sub_of_add_le' h)

@[expose] public def OpaqueFrame (P : Mem 64 → Prop) : Mem 64 → Prop := P

public theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hp : P m) (hk : ∀ m0, P m0 → wp Γ Q X e m0) : wp Γ Q X e m := hk m hp

public theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

public theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length < 2 ^ 64) :
    bytes a bs = (bytes a (bs.take k) ⋆ bytes (a + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hlen : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by
    rw [← List.length_append, List.take_append_drop]; exact Nat.le_of_lt h64
  have h1 := eq_append_At a (bs.take k) (bs.drop k) hlen
  rw [List.take_append_drop, List.length_take_of_le hk] at h1
  exact h1

public theorem bytes_bytes64_eq_array64 (a : BitVec 64) (ws : List (BitVec 64))
    (hfit : 8 * ws.length ≤ 2 ^ 64 := by assumption) :
    bytes a (bytes64 ws) = array64 a ws :=
  (array64_eq_bytes a ws hfit).symm

public theorem bytes64_take_eq : ∀ (ws : List (BitVec 64)) (k : Nat),
    bytes64 (ws.take k) = (bytes64 ws).take (8 * k)
  | [], _ => by simp [bytes64]
  | _, 0 => by simp [bytes64]
  | w :: tl, k + 1 => by
    change Int.toBytes 8 w.toInt ++ bytes64 (tl.take k) =
      (Int.toBytes 8 w.toInt ++ bytes64 tl).take (8 * (k + 1))
    have h8 : (Int.toBytes 8 w.toInt).length = 8 := by simp [Int.toBytes]
    have hmul : 8 * (k + 1) = 8 * k + 8 := rfl
    rw [List.take_append, h8, hmul, Nat.add_sub_cancel,
      List.take_of_length_le (l := Int.toBytes 8 w.toInt)
        (h8 ▸ Nat.le_add_left 8 (8 * k)), bytes64_take_eq tl k]

private theorem toBytes1_u8 (u : UInt8) :
    Int.toBytes 1 (BitVec.ofNat 8 u.toNat).toInt = [u] := by
  have heq : BitVec.ofNat 8 u.toNat = u.toBitVec := BitVec.eq_of_toNat_eq (by simp)
  rw [heq]
  have ha : 0 ≤ (u.toNat : Int) ∧ (u.toNat : Int) < (2 : Int) ^ (8 * 1) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr u.toNat_lt⟩
  have hmod : u.toBitVec.toInt % ((2 : Int) ^ (8 * 1)) = (u.toNat : Int) := by
    rw [BitVec.toInt_eq_msb_cond]
    have hnat : u.toBitVec.toNat = u.toNat := rfl
    rw [hnat]
    cases u.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.emod_eq_of_lt ha.1 ha.2
    · simp only [↓reduceIte]
      have hpow : (2 : Int) ^ (8 * 1) = (2 ^ 8 : Nat) := rfl
      rw [← hpow, Int.sub_emod_right]; exact Int.emod_eq_of_lt ha.1 ha.2
  rw [← Int.toBytes_emod 1 u.toBitVec.toInt]; dsimp only [Int.take]
  rw [hmod]; simp only [Int.toBytes, Int.take]
  rw [Int.emod_eq_of_lt ha.1 ha.2]; simp

public theorem bytes_eq_array_i8 (a : BitVec 64) (bs : List UInt8)
    (h64 : bs.length ≤ 2 ^ 64 := by assumption) :
    bytes a bs = array (t := i8) a (bs.map fun b => BitVec.ofNat 8 b.toNat) := by
  induction bs generalizing a with
  | nil => rw [List.map_nil, bytes_nil, array_nil]
  | cons b tl ih =>
    have htl64 : tl.length ≤ 2 ^ 64 := Nat.le_trans (Nat.le_succ _) h64
    rw [List.map_cons, array_i8_cons, ← ih (a + 1) htl64]
    have h1 : bytes a (b :: tl) = (bytes a [b] ⋆ bytes (a + 1) tl) :=
      eq_append_At a [b] tl (by rw [List.length_singleton, Nat.add_comm]; exact h64)
    rw [h1]; congr 1
    unfold bytes; exact congrArg (fun l => Eq (l.At a)) (toBytes1_u8 b).symm

public theorem bytes_of_array_i8 (a : BitVec 64) (xs : List (BitVec 8))
    (h64 : xs.length ≤ 2 ^ 64 := by assumption) :
    array (t := i8) a xs = bytes a (xs.map fun b => UInt8.ofNat b.toNat) := by
  rw [bytes_eq_array_i8 a _ (by rw [List.length_map]; exact h64)]; congr 1
  rw [List.map_map]; symm
  refine List.map_id'' (fun b => ?_) xs
  apply BitVec.eq_of_toNat_eq; simp

public theorem bytes_to_array64_of_mod8 {a : BitVec 64} {bs : List UInt8}
    (hmod : bs.length % 8 = 0) (h64 : bs.length ≤ 2 ^ 64 := by assumption) :
    ∃ ws : List (BitVec 64), ws.length = bs.length / 8 ∧ bytes64 ws = bs ∧
      bytes a bs = array64 a ws := by
  have h8div : bs.length = 8 * (bs.length / 8) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
  obtain ⟨ws, hlen, hws⟩ := GrindCheckers.Common.exists_words64 (bs.length / 8) bs h8div
  exact ⟨ws, hlen, hws,
    by rw [← hws, bytes_bytes64_eq_array64 a ws (by rw [hlen, ← h8div]; exact h64)]⟩

public theorem bytes64_inj {xs ys : List (BitVec 64)}
    (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj (by rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, h])

public theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := by
  have hb : (b &&& 7#64) = 0#64 := by
    ext i hi
    have hi' := congrArg (fun x : BitVec 64 => x[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
    cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all
  exact toNat_mod8_of_and7 b hb

public theorem split_work_hdr64 {workPtr : BitVec 64} {wBs : List UInt8}
    (hwGe64 : 64 ≤ wBs.length) (hw60 : wBs.length < 2 ^ 60) :
    ∃ hdr0 : List (BitVec 64), hdr0.length = 8 ∧ bytes64 hdr0 = wBs.take 64 ∧
      bytes workPtr wBs = (array64 workPtr hdr0 ⋆ bytes (workPtr + 64#64) (wBs.drop 64)) := by
  have htkL : (wBs.take 64).length = 64 := List.length_take_of_le hwGe64
  obtain ⟨hw0, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr)
    (bs := wBs.take 64) (by rw [htkL]) (by rw [htkL]; decide)
  refine ⟨hw0, by rw [htkL] at hL; exact hL, hB, ?_⟩
  rw [bytes_split_at workPtr wBs 64 hwGe64 (nat_lt_pow64_of_pow60 hw60), hA]

public theorem rejoin_work_hdr64 {workPtr : BitVec 64} {wBs : List UInt8}
    {hdr : List (BitVec 64)} (hL : hdr.length = 8) (hwGe64 : 64 ≤ wBs.length)
    (hw60 : wBs.length < 2 ^ 60) :
    let wBs' := bytes64 hdr ++ wBs.drop 64
    wBs'.length = wBs.length ∧
    bytes workPtr wBs' = (array64 workPtr hdr ⋆ bytes (workPtr + 64#64) (wBs.drop 64)) := by
  have h64 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
  have hlen' : (bytes64 hdr ++ wBs.drop 64).length = wBs.length := by
    rw [List.length_append, h64, List.length_drop, Nat.add_sub_of_le hwGe64]
  refine ⟨hlen', ?_⟩
  rw [bytes_split_at workPtr _ 64 (hlen' ▸ hwGe64) (hlen' ▸ nat_lt_pow64_of_pow60 hw60),
    show (bytes64 hdr ++ wBs.drop 64).take 64 = bytes64 hdr by rw [← h64, List.take_left],
    show (bytes64 hdr ++ wBs.drop 64).drop 64 = wBs.drop 64 by rw [← h64, List.drop_left],
    bytes_bytes64_eq_array64 workPtr hdr (by rw [hL]; decide)]

public theorem split_work_tmp_prob {workPtr : BitVec 64} {wBs : List UInt8}
    (hwGe168 : 168 ≤ wBs.length) (hw60 : wBs.length < 2 ^ 60) :
    ∃ tmpProb0 : List (BitVec 64), tmpProb0.length = 13 ∧
      bytes64 tmpProb0 = (wBs.drop 64).take 104 ∧
      bytes (workPtr + 64#64) (wBs.drop 64) =
        (array64 (workPtr + 64#64) tmpProb0 ⋆ bytes (workPtr + 168#64) (wBs.drop 168)) := by
  have h104 : 104 ≤ (wBs.drop 64).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hwGe168
  have htkL : ((wBs.drop 64).take 104).length = 104 := List.length_take_of_le h104
  obtain ⟨tw, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr + 64#64)
    (bs := (wBs.drop 64).take 104) (by rw [htkL]) (by rw [htkL]; decide)
  refine ⟨tw, by rw [htkL] at hL; exact hL, hB, ?_⟩
  have hdrLt : (wBs.drop 64).length < 2 ^ 64 := by
    rw [List.length_drop]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (nat_lt_pow64_of_pow60 hw60)
  rw [bytes_split_at (workPtr + 64#64) (wBs.drop 64) 104 h104 hdrLt, hA, List.drop_drop,
    show workPtr + 64#64 + BitVec.ofNat 64 104 = workPtr + 168#64 by rw [BitVec.add_assoc]; rfl]

public theorem rejoin_work_tmp_prob {workPtr : BitVec 64} {wBs : List UInt8}
    {hdr tmpP : List (BitVec 64)} (hL : hdr.length = 8) (hTL : tmpP.length = 13)
    (hwGe168 : 168 ≤ wBs.length) (hw60 : wBs.length < 2 ^ 60) :
    let wBs' := bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168
    wBs'.length = wBs.length ∧
    wBs'.take bwenOutHdrBytes = bytes64 hdr ∧
    bytes workPtr wBs' =
      (array64 workPtr hdr ⋆ array64 (workPtr + 64#64) tmpP ⋆
        bytes (workPtr + 168#64) (wBs.drop 168)) := by
  have h1 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
  have h2 : (bytes64 tmpP).length = 104 := by rw [bytes64_length_eq, hTL]
  have hlen' : (bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168).length = wBs.length := by
    simp only [List.length_append, h1, h2, List.length_drop]
    exact Nat.add_sub_of_le hwGe168
  refine ⟨hlen', ?_, ?_⟩
  · have h64 : bwenOutHdrBytes = (bytes64 hdr).length := by rw [h1]; rfl
    rw [List.append_assoc, h64, List.take_left]
  · have h64Le : 64 ≤ wBs.length := Nat.le_trans (by decide) hwGe168
    rw [bytes_split_at workPtr _ 64 (hlen' ▸ h64Le) (hlen' ▸ nat_lt_pow64_of_pow60 hw60)]
    have ht1 : (bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168).take 64 = bytes64 hdr := by
      rw [List.append_assoc, ← h1, List.take_left]
    have hd1 : (bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168).drop 64 =
        bytes64 tmpP ++ wBs.drop 168 := by
      rw [List.append_assoc, ← h1, List.drop_left]
    have hremLt : (bytes64 tmpP ++ wBs.drop 168).length < 2 ^ 64 := by
      rw [List.length_append, h2, List.length_drop]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) 104)
        (Nat.add_le_add_left (Nat.le_of_lt hw60) 104)) (by decide)
    rw [ht1, hd1,
      bytes_split_at (workPtr + 64#64) (bytes64 tmpP ++ wBs.drop 168) 104
        (by rw [List.length_append, h2]; exact Nat.le_add_right _ _) hremLt,
      ← h2, List.take_left, List.drop_left, h2,
      bytes_bytes64_eq_array64 workPtr hdr (by rw [hL]; decide),
      bytes_bytes64_eq_array64 (workPtr + 64#64) tmpP (by rw [hTL]; decide),
      show workPtr + 64#64 + BitVec.ofNat 64 104 = workPtr + 168#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl

public theorem split_cfg_hdr4 {cfgPtr : BitVec 64} {cBs : List UInt8}
    (hcGe32 : 32 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0) (hc60 : cBs.length < 2 ^ 60) :
    ∃ cws : List (BitVec 64), cws.length = cBs.length / 8 ∧ 4 ≤ cws.length ∧
      bytes64 cws = cBs ∧
      bytes cfgPtr cBs =
        (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
          array64 (cfgPtr + 32#64) (cws.drop 4)) := by
  obtain ⟨cws, hcwsL, hcwsB, hCarr⟩ :=
    bytes_to_array64_of_mod8 (a := cfgPtr) hcMod8 (nat_le_pow64_of_pow60 hc60)
  have hcwsGe4 : 4 ≤ cws.length := by
    rw [hcwsL]; exact Nat.div_le_div_right (c := 8) hcGe32
  refine ⟨cws, hcwsL, hcwsGe4, hcwsB, ?_⟩
  rw [hCarr, array64_split_at cfgPtr cws 4 hcwsGe4]
  have htk4 : cws.take 4 =
      [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] := by
    rcases cws with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _⟩⟩⟩⟩ <;> try simp at hcwsGe4
    rfl
  rw [htk4]

/-! ## 2. `BwenProb` & `BwenL0CardState` Struct / Layout Helpers -/

@[expose] public def bwenProbStruct_ofWords (ws : List (BitVec 64)) : BwenProbStruct :=
  { n := ws.getD 0 0#64, p := ws.getD 1 0#64, nGroups := ws.getD 2 0#64,
    pX := ws.getD 3 0#64, pY := ws.getD 4 0#64, pLamPos := ws.getD 5 0#64,
    pLamNeg := ws.getD 6 0#64, pRho := ws.getD 7 0#64, pLo := ws.getD 8 0#64,
    pHi := ws.getD 9 0#64, pGroupPtr := ws.getD 10 0#64,
    pGroupKind := ws.getD 11 0#64, pGroupW := ws.getD 12 0#64 }

public theorem bwenProbStruct_ofWords_toWords (ws : List (BitVec 64)) (h : ws.length = 13) :
    (bwenProbStruct_ofWords ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  rfl

public theorem unifiedProb_eq_of_fields {P' P : UnifiedProb}
    (hn : P'.n = P.n) (hp : P'.p = P.p) (hng : P'.ng = P.ng)
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩
      ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩)
    (hy : ∀ i, P'.y i = P.y ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hn⟩)
    (hc : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
          P'.lamNeg j = P.lamNeg ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
          P'.rho j = P.rho ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
          P'.lo j = P.lo ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩ ∧
          P'.hi j = P.hi ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hp⟩)
    (hgp : ∀ k, P'.gPtr k = P.gPtr ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩)
    (hgk : ∀ g, P'.gKind g = P.gKind ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩ ∧
          P'.gWeight g = P.gWeight ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩) :
    P' = P := by
  cases P'; cases P; simp only at hn hp hng; subst hn hp hng
  congr 1
  · funext i j; exact hX i j
  · funext i; exact hy i
  · funext j; exact (hc j).1
  · funext j; exact (hc j).2.1
  · funext j; exact (hc j).2.2.1
  · funext j; exact (hc j).2.2.2.1
  · funext j; exact (hc j).2.2.2.2
  · funext k; exact hgp k
  · funext g; exact (hgk g).1
  · funext g; exact (hgk g).2

private theorem align8_u32_words_ge (m : Nat) : m ≤ 2 * (bwenAlign8 (m * 4) / 8) := by
  have h1 : m * 4 ≤ bwenAlign8 (m * 4) := n_le_align8 (m * 4)
  rw [← bwenAlign8_div8_mul8 (m * 4),
    show bwenAlign8 (m * 4) / 8 * 8 = 2 * (bwenAlign8 (m * 4) / 8) * 4 by
      rw [Nat.mul_comm 2 _, Nat.mul_assoc]] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by decide)

public theorem parsedProbLayout_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs} (hlay : ParsedProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧ pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz
  unfold bwenWireHdrBytes at hsz
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  have hCore8 : 64 + n * p * 8 + n * 8 + p * 40 = (8 + n * p + n + 5 * p) * 8 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 5 p 8,
      Nat.mul_left_comm 5 p 8]
  have h5p : 8 + n * p + n + p + p + p + p + p = 8 + n * p + n + 5 * p := by
    have : 5 * p = p + p + p + p + p := by
      show (1 + 1 + 1 + 1 + 1) * p = _
      simp only [Nat.add_mul, Nat.one_mul]
    rw [this]; simp only [Nat.add_assoc]
  have h1 : 8 + n * p + n + 5 * p ≤ pws.length := by
    apply Nat.le_of_mul_le_mul_right (c := 8) _ (by decide)
    rw [← hCore8, ← hsz]
    split
    · exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · exact Nat.le_refl _
  have h1' : 8 + n * p + n + p + p + p + p + p ≤ pws.length := h5p.symm ▸ h1
  have hl7 := h1'
  have hl6 := Nat.le_trans (Nat.le_add_right _ p) hl7
  have hl5 := Nat.le_trans (Nat.le_add_right _ p) hl6
  have hl4 := Nat.le_trans (Nat.le_add_right _ p) hl5
  have hl3 := Nat.le_trans (Nat.le_add_right _ p) hl4
  have hl2 := Nat.le_trans (Nat.le_add_right _ p) hl3
  have hl1 := Nat.le_trans (Nat.le_add_right _ n) hl2
  refine ⟨hxW ▸ take_drop_len hl1, hyW ▸ take_drop_len hl2, hlpW ▸ take_drop_len hl3,
    hlnW ▸ take_drop_len hl4, hrhoW ▸ take_drop_len hl5, hloW ▸ take_drop_len hl6,
    hhiW ▸ take_drop_len hl7, fun hgp _ => ?_⟩
  rcases hgPos hgp with ⟨_, _, _, hgP, hgK, hgW⟩
  simp only [hgp, ↓reduceIte] at hsz
  have hFull8 : pws.length * 8 =
      (8 + n * p + n + 5 * p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8 + ng) * 8 := by
    rw [← hsz, Nat.add_mul _ ng 8, Nat.add_mul _ (bwenAlign8 (ng * 4) / 8) 8,
      Nat.add_mul _ (bwenAlign8 ((ng + 1) * 4) / 8) 8,
      bwenAlign8_div8_mul8, bwenAlign8_div8_mul8, ← hCore8]
  have hFull := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) hFull8
  have hg3 : (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
      bwenAlign8 (ng * 4) / 8) + ng ≤ pws.length := by
    rw [h5p, hFull]; exact Nat.le_refl _
  have hg2 := Nat.le_trans (Nat.le_add_right _ ng) hg3
  refine ⟨?_, ?_, hgW ▸ take_drop_len hg3⟩
  · rw [hgP, List.length_take, unpackU64ToU32_length,
      take_drop_len (Nat.le_trans (Nat.le_add_right _ _) hg2)]
    exact Nat.min_eq_left (align8_u32_words_ge (ng + 1))
  · rw [hgK, List.length_take, unpackU64ToU32_length, take_drop_len hg2]
    exact Nat.min_eq_left (align8_u32_words_ge ng)

public theorem cardStateMem_split_cert (stPtr : BitVec 64) (st : BwenL0CardStateStruct) :
    BwenL0CardStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
           st.poolLen, st.minDLo, st.nodesExplored]) := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).drop 9 =
      [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
       st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
       st.poolLen, st.minDLo, st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]

public theorem l0CardPtEq_trans {st2 st1 st0 : BwenL0CardStateStruct}
    (h1 : L0CardPtEq st2 st1) (h2 : L0CardPtEq st1 st0) : L0CardPtEq st2 st0 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.2⟩

public theorem list_set_getD_eq {α : Type} (l : List α) (d : α) (i k : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD k d = if k = i then v else l.getD k d := by
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi : k < (l.set k v).length),
      List.getElem_set_self, Option.getD_some]
  · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

/-! ## 3. `finCount` Prefix Helpers & `array64` Slot/Row Splitters -/

public theorem finCount_range_step {p : Nat} (f : Fin p → Bool) {j : Nat} (hj : j < p) :
    finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p => (decide (k.val < j)) && f k) +
        (if f ⟨j, hj⟩ then 1 else 0) := by
  have hdisj : ∀ k : Fin p, ((decide (k.val < j)) && f k) = true →
      ((decide (k.val = j)) && f k) = false := by
    intro k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    simp [Nat.ne_of_lt hk.1]
  have hOr : finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p =>
        ((decide (k.val < j)) && f k) || ((decide (k.val = j)) && f k)) :=
    finCount_congr fun k => by
      by_cases h1 : k.val < j
      · simp [h1, Nat.lt_succ_of_lt h1, Nat.ne_of_lt h1]
      · by_cases h2 : k.val = j
        · simp [h2]
        · have h3 : ¬(k.val < j + 1) := fun h => h1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) h2)
          simp only [h1, h2, h3, decide_false, Bool.false_and, Bool.false_or]
  have hSingle : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
      if f ⟨j, hj⟩ then 1 else 0 := by
    have hc : finCount (fun k : Fin p => (decide (k.val = j)) && f k) =
        finCount (fun k : Fin p => if k = ⟨j, hj⟩ then f ⟨j, hj⟩ else false) :=
      finCount_congr fun k => by
        by_cases hkj : k = ⟨j, hj⟩
        · subst hkj; simp
        · have hv : k.val ≠ j := fun h => hkj (Fin.ext h)
          simp [hkj, hv]
    rw [hc]
    have hu := finCount_update (fun (_ : Fin p) => false) ⟨j, hj⟩ (f ⟨j, hj⟩)
    rw [finCount_false] at hu
    have huc : finCount (fun i : Fin p => if i = ⟨j, hj⟩ then f ⟨j, hj⟩ else false) =
        finCount (fun i : Fin p => decide (i = ⟨j, hj⟩) && f ⟨j, hj⟩) :=
      finCount_congr fun i => by by_cases h : i = ⟨j, hj⟩ <;> simp [h]
    rw [huc]
    cases hfj : f ⟨j, hj⟩ <;> simp [hfj] at hu ⊢ <;> exact hu
  rw [hOr, finCount_add_disjoint _ _ hdisj, hSingle]

public theorem finCount_range_zero {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < 0)) && f k) = 0 := by
  have hc : finCount (fun k : Fin p => (decide (k.val < 0)) && f k) =
      finCount (fun (_ : Fin p) => false) :=
    finCount_congr fun k => by simp
  rw [hc]; exact finCount_false

public theorem finCount_range_full {p : Nat} (f : Fin p → Bool) :
    finCount (fun k : Fin p => (decide (k.val < p)) && f k) = finCount f :=
  finCount_congr fun k => by simp [k.isLt]

private theorem row_ptr_eq {base aBV pBV : BitVec 64} {a p : Nat}
    (ha : aBV.toNat = a) (hpEq : pBV.toNat = p) (hlt : a * p < 2 ^ 58) :
    base + BitVec.ofNat 64 (8 * (a * p)) = base + aBV * pBV * 8#64 := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, ha, hpEq]
  rw [Nat.mod_eq_of_lt (n_mul8_lt64 hlt), Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
    show 8 % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (Nat.mul_comm _ 8 ▸ n_mul8_lt64 hlt), Nat.mul_comm]

private theorem row_ptr_add_eq {base : BitVec 64} {x y : Nat} (hlt : x + y < 2 ^ 58) :
    base + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) =
      base + BitVec.ofNat 64 (8 * (x + y)) := by
  have hx : x < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have hy : y < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (n_mul8_lt64 hx), Nat.mod_eq_of_lt (n_mul8_lt64 hy),
    ← Nat.mul_add, Nat.mod_eq_of_lt (n_mul8_lt64 hlt)]

public theorem array64_slot_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {Q : Nat} {aBV : BitVec 64}
    (hlen : ws.length = Q) (ha : aBV.toNat < Q) (hQ : Q ≤ l0CardMaxP) :
    array64 base ws =
      (array64 (base + aBV * 8#64) [ws.getD aBV.toNat 0#64] ⋆
        (array64 base (ws.take aBV.toNat) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat + 1))) (ws.drop (aBV.toNat + 1)))) := by
  have ha1lt58 : aBV.toNat + 1 < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_trans ha hQ) (by decide)
  have halt58 : aBV.toNat < 2 ^ 58 := Nat.lt_trans (Nat.lt_succ_self _) ha1lt58
  have haddr : base + BitVec.ofNat 64 (8 * aBV.toNat) = base + aBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (n_mul8_lt64 halt58), show 8 % 2 ^ 64 = 8 from rfl,
      Nat.mul_comm aBV.toNat 8, Nat.mod_eq_of_lt (n_mul8_lt64 halt58)]
  have haddr2 := row_ptr_add_eq (base := base) ha1lt58
  rw [Nat.mul_one] at haddr2
  have haWs : aBV.toNat < ws.length := hlen ▸ ha
  have h1le : 1 ≤ (ws.drop aBV.toNat).length := by
    rw [List.length_drop]; exact Nat.sub_pos_of_lt haWs
  have htake1 : (ws.drop aBV.toNat).take 1 = [ws.getD aBV.toNat 0#64] := by
    apply List.ext_getElem (by rw [List.length_take_of_le h1le]; rfl)
    intro i _ hi2
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt hi2)
    subst hi0
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haWs, Option.getD_some]
  rw [array64_split_at base ws aBV.toNat (Nat.le_of_lt haWs),
    array64_split_at (base + BitVec.ofNat 64 (8 * aBV.toNat)) (ws.drop aBV.toNat) 1 h1le,
    List.drop_drop, htake1, haddr2, haddr]
  ac_rfl

public theorem array64_slot_rejoin {base : BitVec 64} {ws : List (BitVec 64)}
    {Q : Nat} {aBV v : BitVec 64}
    (hlen : ws.length = Q) (ha : aBV.toNat < Q) (hQ : Q ≤ l0CardMaxP) :
    let ws' := ws.set aBV.toNat v
    ws'.length = Q ∧
    (∀ r : Nat, ws'.getD r 0#64 = if r = aBV.toNat then v else ws.getD r 0#64) ∧
    (array64 (base + aBV * 8#64) [v] ⋆
      (array64 base (ws.take aBV.toNat) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat + 1))) (ws.drop (aBV.toNat + 1)))) =
      array64 base ws' := by
  have haWs : aBV.toNat < ws.length := hlen ▸ ha
  have hlen' : (ws.set aBV.toNat v).length = Q := by simp [hlen]
  refine ⟨hlen', fun r => list_set_getD_eq ws 0#64 aBV.toNat r v haWs, ?_⟩
  symm
  have hsp := array64_slot_split_eq (base := base) (ws := ws.set aBV.toNat v) hlen' ha hQ
  have hv : (ws.set aBV.toNat v).getD aBV.toNat 0#64 = v := by
    rw [list_set_getD_eq ws 0#64 aBV.toNat aBV.toNat v haWs]; simp
  have htk : (ws.set aBV.toNat v).take aBV.toNat = ws.take aBV.toNat := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_take, List.length_take, List.length_set] at hi1 hi2 ⊢
    rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi2 (Nat.min_le_left _ _)))]
  have hdr : (ws.set aBV.toNat v).drop (aBV.toNat + 1) = ws.drop (aBV.toNat + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_drop, List.length_drop, List.length_set] at hi1 hi2 ⊢
    rw [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_add_right _ i)))]
  rw [hv, htk, hdr] at hsp
  exact hsp

private theorem maxP_prod_lt58 {M p : Nat} (hM : M ≤ l0CardMaxP) (hp : p ≤ l0CardMaxP) :
    M * p < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hM hp) (by decide)

public theorem array64_row_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {M p : Nat} {aBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (ha : aBV.toNat < M) (hpEq : pBV.toNat = p)
    (hM : M ≤ l0CardMaxP) (hp : p ≤ l0CardMaxP) :
    array64 base ws =
      (array64 (base + aBV * pBV * 8#64) ((ws.drop (aBV.toNat * p)).take p) ⋆
        (array64 base (ws.take (aBV.toNat * p)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)))
           (ws.drop (aBV.toNat * p + p)))) := by
  have h1 : aBV.toNat * p ≤ ws.length := hlen ▸ Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length :=
    hlen ▸ (Nat.succ_mul aBV.toNat p).symm ▸ Nat.mul_le_mul_right p ha
  have hprod := maxP_prod_lt58 hM hp
  have hlt1 : aBV.toNat * p < 2 ^ 58 := Nat.lt_of_le_of_lt (hlen ▸ h1) hprod
  have hlt2 : aBV.toNat * p + p < 2 ^ 58 := Nat.lt_of_le_of_lt (hlen ▸ h2) hprod
  rw [array64_split_at base ws (aBV.toNat * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (aBV.toNat * p)))
      (ws.drop (aBV.toNat * p)) p (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, row_ptr_add_eq hlt2, row_ptr_eq (base := base) rfl hpEq hlt1]
  ac_rfl

public theorem array64_adj_rows_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {M p : Nat} {posBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (hpos0 : 0 < posBV.toNat) (hposM : posBV.toNat < M)
    (hpEq : pBV.toNat = p) (hM : M ≤ l0CardMaxP) (hp : p ≤ l0CardMaxP) :
    array64 base ws =
      (array64 (base + (posBV - 1#64) * pBV * 8#64)
          ((ws.drop ((posBV.toNat - 1) * p)).take p) ⋆
        array64 (base + posBV * pBV * 8#64)
          ((ws.drop (posBV.toNat * p)).take p) ⋆
        (array64 base (ws.take ((posBV.toNat - 1) * p)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
           (ws.drop (posBV.toNat * p + p)))) := by
  have hpm1 : (posBV - 1#64).toNat = posBV.toNat - 1 := bv_sub1_toNat hpos0
  have h1 : (posBV.toNat - 1) * p ≤ ws.length :=
    hlen ▸ Nat.mul_le_mul_right p (Nat.le_trans (Nat.sub_le _ 1) (Nat.le_of_lt hposM))
  have h2 : (posBV.toNat - 1) * p + p = posBV.toNat * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show posBV.toNat - 1 + 1 = posBV.toNat from
      Nat.sub_add_cancel hpos0]
  have h3 : posBV.toNat * p + p ≤ ws.length :=
    hlen ▸ (Nat.succ_mul posBV.toNat p).symm ▸ Nat.mul_le_mul_right p hposM
  have hprod := maxP_prod_lt58 hM hp
  have hlt3 : posBV.toNat * p + p < 2 ^ 58 := Nat.lt_of_le_of_lt (hlen ▸ h3) hprod
  have hlt2 : posBV.toNat * p < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt3
  have hlt1 : (posBV.toNat - 1) * p < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ p) (h2.symm ▸ hlt2)
  have haddr_lo := row_ptr_eq (base := base) hpm1 hpEq hlt1
  have haddr_hi :
      base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)) + BitVec.ofNat 64 (8 * p) =
        base + posBV * pBV * 8#64 := by
    rw [row_ptr_add_eq (h2.symm ▸ hlt2), h2, row_ptr_eq (base := base) rfl hpEq hlt2]
  have haddr_tail :
      base + posBV * pBV * 8#64 + BitVec.ofNat 64 (8 * p) =
        base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)) := by
    rw [← row_ptr_eq (base := base) rfl hpEq hlt2, row_ptr_add_eq hlt3]
  have h2le : (posBV.toNat - 1) * p + p ≤ ws.length :=
    h2.symm ▸ Nat.le_trans (Nat.le_add_right _ _) h3
  rw [array64_split_at base ws ((posBV.toNat - 1) * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)))
      (ws.drop ((posBV.toNat - 1) * p)) p (List.length_drop ▸ Nat.le_sub_of_add_le' h2le),
    List.drop_drop, h2, haddr_hi,
    array64_split_at (base + posBV * pBV * 8#64) (ws.drop (posBV.toNat * p)) p
      (List.length_drop ▸ Nat.le_sub_of_add_le' h3),
    List.drop_drop, haddr_tail, haddr_lo]
  ac_rfl

public theorem row_take_len {ws : List (BitVec 64)} {M p a : Nat}
    (hlen : ws.length = M * p) (ha : a < M) :
    ((ws.drop (a * p)).take p).length = p :=
  take_drop_len (hlen ▸ Nat.succ_mul a p ▸ Nat.mul_le_mul_right p ha)

public theorem row_take_getD {ws : List (BitVec 64)} {a p j : Nat} (hj : j < p) :
    ((ws.drop (a * p)).take p).getD j 0#64 = ws.getD (a * p + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

public theorem array64_row_rejoin {base : BitVec 64} {ws rowNew : List (BitVec 64)}
    {M p : Nat} {aBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (hrow : rowNew.length = p)
    (ha : aBV.toNat < M) (hpEq : pBV.toNat = p)
    (hM : M ≤ l0CardMaxP) (hp : p ≤ l0CardMaxP) :
    let ws' := ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)
    ws'.length = M * p ∧
    (∀ r : Nat, r < M → ∀ j : Nat, j < p →
      ws'.getD (r * p + j) 0#64 =
        if r = aBV.toNat then rowNew.getD j 0#64 else ws.getD (r * p + j) 0#64) ∧
    (array64 (base + aBV * pBV * 8#64) rowNew ⋆
      (array64 base (ws.take (aBV.toNat * p)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)))
         (ws.drop (aBV.toNat * p + p)))) = array64 base ws' := by
  have h1 : aBV.toNat * p ≤ ws.length := hlen ▸ Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length :=
    hlen ▸ (Nat.succ_mul aBV.toNat p).symm ▸ Nat.mul_le_mul_right p ha
  have hlt1 : (ws.take (aBV.toNat * p)).length = aBV.toNat * p := List.length_take_of_le h1
  have hlen12 : (ws.take (aBV.toNat * p) ++ rowNew).length = aBV.toNat * p + p := by
    rw [List.length_append, hlt1, hrow]
  have hlen' :
      (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).length = M * p := by
    rw [List.length_append, hlen12, List.length_drop, Nat.add_sub_of_le h2, hlen]
  refine ⟨hlen', ?_, ?_⟩
  · intro r _ j hj
    by_cases hlt : r < aBV.toNat
    · have hidx : r * p + j < aBV.toNat * p :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (Nat.succ_mul r p ▸ Nat.mul_le_mul_right p hlt)
      have hne : r ≠ aBV.toNat := Nat.ne_of_lt hlt
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hlen12 ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)),
        List.getElem?_append_left (hlt1 ▸ hidx), List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : r = aBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen12 ▸ Nat.add_lt_add_left hj _),
          List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq hlt1) (Nat.le_add_right _ _)),
          hlt1, Nat.add_sub_cancel_left]
      · have hgt : aBV.toNat < r := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hge : aBV.toNat * p + p ≤ r * p + j :=
          Nat.le_trans (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right p hgt) (Nat.le_add_right _ _)
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (hlen12 ▸ hge), hlen12, List.getElem?_drop,
          Nat.add_sub_of_le hge]
  · symm
    have hsp := array64_row_split_eq (base := base)
      (ws := ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p))
      hlen' ha hpEq hM hp
    have htake : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).take
        (aBV.toNat * p) = ws.take (aBV.toNat * p) := by
      rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.take_of_length_le (Nat.le_of_eq hlt1)]
    have hmid : ((ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p)).take p = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.drop_of_length_le (Nat.le_of_eq hlt1), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hrow.symm),
        List.take_of_length_le (Nat.le_of_eq hrow)]
    have hdrop : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p + p) = ws.drop (aBV.toNat * p + p) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen12.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen12), List.nil_append]
    rw [htake, hmid, hdrop] at hsp
    exact hsp

public theorem array64_take_adj_merge {base : BitVec 64} {ws : List (BitVec 64)}
    {Q p : Nat} {idxBV pBV : BitVec 64}
    (hlen : ws.length = Q * p) (h0 : 0 < idxBV.toNat) (hQ : idxBV.toNat < Q)
    (hpEq : pBV.toNat = p) (hQMax : Q ≤ l0CardMaxP) (hpMax : p ≤ l0CardMaxP) :
    (array64 base (ws.take ((idxBV.toNat - 1) * p)) ⋆
      array64 (base + (idxBV - 1#64) * pBV * 8#64) ((ws.drop ((idxBV.toNat - 1) * p)).take p)) =
      array64 base (ws.take (idxBV.toNat * p)) := by
  have hpm1 : (idxBV - 1#64).toNat = idxBV.toNat - 1 := bv_sub1_toNat h0
  have h1 : (idxBV.toNat - 1) * p ≤ ws.length :=
    hlen ▸ Nat.mul_le_mul_right p (Nat.le_trans (Nat.sub_le _ 1) (Nat.le_of_lt hQ))
  have h2 : (idxBV.toNat - 1) * p + p = idxBV.toNat * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show idxBV.toNat - 1 + 1 = idxBV.toNat from
      Nat.sub_add_cancel h0]
  have hlt1 : (idxBV.toNat - 1) * p < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (hlen ▸ h1) (maxP_prod_lt58 hQMax hpMax)
  have hstep : ws.take ((idxBV.toNat - 1) * p) ++ (ws.drop ((idxBV.toNat - 1) * p)).take p =
      ws.take (idxBV.toNat * p) := by
    rw [← h2, ← List.take_append_drop ((idxBV.toNat - 1) * p) (ws.take ((idxBV.toNat - 1) * p + p)),
      List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take]
    simp
  rw [← hstep, array64_append, List.length_take_of_le h1, row_ptr_eq (base := base) hpm1 hpEq hlt1]

/-! ## 4. Unified Bidirectional Work-Slab Split & Pointer Offsets -/

private theorem mul8_add (a b : Nat) : 8 * (a + b) = 8 * a + b * 8 := by
  rw [Nat.mul_add, Nat.mul_comm 8 b]

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (x y : Nat) (h : x + y < 2 ^ 60) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  have hxy : x + y < 2 ^ 64 := nat_lt_pow64_of_pow60 h
  have hx : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right x y) hxy
  have hy : y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left y x) hxy
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

/-- Unified bidirectional `work` slab splitter for BOTH `bwen_l0_card_solve_bytes` (`slots = poolM`,
`flags = 0`) AND `bwen_l0_card_path_bytes` (`slots = Q`, `flags = 8`)! -/
public theorem l0_card_work_slab_split {workPtr : BitVec 64} {wBs : List UInt8}
    {n p slots flags : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0CardMaxP)
    (hs1 : 1 ≤ slots)
    (hsM : ((flags &&& 8) = 0 ∧ slots ≤ l0CardMaxM) ∨ ((flags &&& 8) ≠ 0 ∧ slots ≤ p))
    (hwLe : bwenL0CardWorkBytes n p slots flags ≤ wBs.length) (hw60 : wBs.length < 2 ^ 60)
    (hwMod : wBs.length % 8 = 0) :
    let stride := bwenAlign8 p
    let oPHi := bwenOutHdrBytes
    let oPBeta := oPHi + slots * 8
    let oProb := oPBeta + slots * p * 8
    let oSt := oProb + bwenAlign8 104
    let oW2n := oSt + bwenAlign8 192
    let oBCand := oW2n + 2 * n * 8
    let oTCand := oBCand + p * 8
    let oRCand := oTCand + n * 8
    let oCj := oRCand + n * 8
    let oG := oCj + p * 8
    let oCur := oG + p * 8
    let oStk := oCur + stride
    let oEnd := oStk + (p + 2) * stride
    ∃ (hdrWs pHiWs pBetaWs probWs stWs w2nWs bcWs tcWs rcWs cjWs gWs : List (BitVec 64))
      (curBs stkBs : List (BitVec 8)) (tailBs : List UInt8),
      hdrWs.length = 8 ∧ pHiWs.length = slots ∧ pBetaWs.length = slots * p ∧
      probWs.length = 13 ∧ stWs.length = 24 ∧ w2nWs.length = 2 * n ∧
      bcWs.length = p ∧ tcWs.length = n ∧ rcWs.length = n ∧ cjWs.length = p ∧ gWs.length = p ∧
      curBs.length = stride ∧ stkBs.length = (p + 2) * stride ∧
      tailBs.length = wBs.length - oEnd ∧
      (bytes64 hdrWs = wBs.take bwenOutHdrBytes) ∧
      (bytes workPtr wBs =
        (array64 workPtr hdrWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oPHi) pHiWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oProb) probWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) stWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) w2nWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) bcWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) tcWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) rcWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) cjWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) gWs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curBs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkBs ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs)) ∧
      (∀ (hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
         (cur' stk' : List (BitVec 8)),
        hdr'.length = 8 → pHi'.length = slots → pBeta'.length = slots * p →
        prob'.length = 13 → st'.length = 24 → w2n'.length = 2 * n →
        bc'.length = p → tc'.length = n → rc'.length = n → cj'.length = p → g'.length = p →
        cur'.length = stride → stk'.length = (p + 2) * stride →
        ∃ wBs' : List UInt8,
          wBs'.length = wBs.length ∧
          wBs'.take bwenOutHdrBytes = bytes64 hdr' ∧
          (wBs'.drop bwenOutHdrBytes).take (8 * slots) = bytes64 pHi' ∧
          (wBs'.drop (bwenOutHdrBytes + 8 * slots)).take (8 * (slots * p)) = bytes64 pBeta' ∧
          bytes workPtr wBs' =
            (array64 workPtr hdr' ⋆
              array64 (workPtr + BitVec.ofNat 64 oPHi) pHi' ⋆
              array64 (workPtr + BitVec.ofNat 64 oPBeta) pBeta' ⋆
              array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
              array64 (workPtr + BitVec.ofNat 64 oSt) st' ⋆
              array64 (workPtr + BitVec.ofNat 64 oW2n) w2n' ⋆
              array64 (workPtr + BitVec.ofNat 64 oBCand) bc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oTCand) tc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oRCand) rc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oCj) cj' ⋆
              array64 (workPtr + BitVec.ofNat 64 oG) g' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oCur) cur' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stk' ⋆
              bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs)) := by
  intro stride oPHi oPBeta oProb oSt oW2n oBCand oTCand oRCand oCj oG oCur oStk oEnd
  have hNeedEq : bwenL0CardWorkBytes n p slots flags = oEnd :=
    bwenL0CardWorkBytes_eq_of_valid hn1 hnM hp1 hpM hs1 hsM
  have hEndLe : oEnd ≤ wBs.length := hNeedEq ▸ hwLe
  have hStkLe : oStk ≤ wBs.length := Nat.le_trans (Nat.le_add_right oStk _) hEndLe
  have hCurLe : oCur ≤ wBs.length := Nat.le_trans (Nat.le_add_right oCur _) hStkLe
  have hw64 : wBs.length < 2 ^ 64 := nat_lt_pow64_of_pow60 hw60
  obtain ⟨wWs, hwWsL, hwBytes, _⟩ :=
    bytes_to_array64_of_mod8 (a := workPtr) hwMod (Nat.le_of_lt hw64)
  let n0 := 8; let n1 := slots; let n2 := slots * p; let n3 := 13; let n4 := 24
  let n5 := 2 * n; let n6 := p; let n7 := n; let n8 := n; let n9 := p; let n10 := p
  let hdrWs := wWs.take n0; let r1 := wWs.drop n0
  let pHiWs := r1.take n1; let r2 := r1.drop n1
  let pBetaWs := r2.take n2; let r3 := r2.drop n2
  let probWs := r3.take n3; let r4 := r3.drop n3
  let stWs := r4.take n4; let r5 := r4.drop n4
  let w2nWs := r5.take n5; let r6 := r5.drop n5
  let bcWs := r6.take n6; let r7 := r6.drop n6
  let tcWs := r7.take n7; let r8 := r7.drop n7
  let rcWs := r8.take n8; let r9 := r8.drop n8
  let cjWs := r9.take n9; let r10 := r9.drop n9
  let gWs := r10.take n10
  let curBytes := (wBs.drop oCur).take stride
  let stkBytes := (wBs.drop oStk).take ((p + 2) * stride)
  let tailBs := wBs.drop oEnd
  have hcurB_len : curBytes.length = stride := take_drop_len hStkLe
  have hstkB_len : stkBytes.length = (p + 2) * stride := take_drop_len hEndLe
  have htailB_len : tailBs.length = wBs.length - oEnd := List.length_drop
  let curBs := curBytes.map fun b => BitVec.ofNat 8 b.toNat
  let stkBs := stkBytes.map fun b => BitVec.ofNat 8 b.toNat
  have hoCur8 : 8 * (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10) = oCur := by
    dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, oCur, oG, oCj, oRCand, oTCand,
      oBCand, oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]
    simp only [mul8_add]; rfl
  have hA1 : workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride =
      workPtr + BitVec.ofNat 64 oStk :=
    bv64_add_ofNat_assoc workPtr oCur stride (Nat.lt_of_le_of_lt hStkLe hw60)
  have hA2 : workPtr + BitVec.ofNat 64 oStk + BitVec.ofNat 64 ((p + 2) * stride) =
      workPtr + BitVec.ofNat 64 oEnd :=
    bv64_add_ofNat_assoc workPtr oStk ((p + 2) * stride) (Nat.lt_of_le_of_lt hEndLe hw60)
  have hSplitBytes : bytes workPtr wBs =
      (bytes workPtr (wBs.take oCur) ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curBs ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkBs ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs) := by
    have hdr1Lt : (wBs.drop oCur).length < 2 ^ 64 :=
      List.length_drop ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hw64
    have hdr2Lt : ((wBs.drop oCur).drop stride).length < 2 ^ 64 :=
      List.length_drop ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdr1Lt
    have hdr2Le : (p + 2) * stride ≤ ((wBs.drop oCur).drop stride).length := by
      rw [List.drop_drop, List.length_drop]; exact Nat.le_sub_of_add_le' hEndLe
    rw [bytes_split_at workPtr wBs oCur hCurLe hw64,
      bytes_split_at (workPtr + BitVec.ofNat 64 oCur) (wBs.drop oCur) stride
        (List.length_drop ▸ Nat.le_sub_of_add_le' hStkLe) hdr1Lt,
      bytes_split_at (workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride)
        ((wBs.drop oCur).drop stride) ((p + 2) * stride) hdr2Le hdr2Lt]
    simp only [List.drop_drop]
    rw [hA1, hA2]; dsimp only [curBs, stkBs]
    have hcur64 : curBytes.length ≤ 2 ^ 64 :=
      Nat.le_of_lt (hcurB_len ▸ Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left stride oCur) hStkLe) hw64)
    have hstk64 : stkBytes.length ≤ 2 ^ 64 :=
      Nat.le_of_lt (hstkB_len ▸ Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left _ oStk) hEndLe) hw64)
    rw [← bytes_eq_array_i8 _ curBytes hcur64, ← bytes_eq_array_i8 _ stkBytes hstk64]
    dsimp only [curBytes, stkBytes, tailBs, oStk, oEnd]
    ac_rfl
  have hWordsLe : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 ≤ wWs.length := by
    apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
    rw [hoCur8, ← bytes64_length_eq wWs, hwBytes]; exact hCurLe
  have hTakeCur : bytes workPtr (wBs.take oCur) =
      array64 workPtr (wWs.take (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10)) := by
    have htk8 : 8 * (wWs.take (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10)).length ≤
        2 ^ 64 := by
      rw [List.length_take_of_le hWordsLe, hoCur8]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hCurLe hw64)
    rw [← bytes_bytes64_eq_array64 workPtr _ htk8]; congr 1
    have h1 := bytes64_take_eq wWs (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10)
    rw [hwBytes, hoCur8] at h1; exact h1.symm
  have hPrefixSplit : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : List (BitVec 64)),
      a0.length = 8 → a1.length = slots → a2.length = slots * p → a3.length = 13 →
      a4.length = 24 → a5.length = 2 * n → a6.length = p → a7.length = n →
      a8.length = n → a9.length = p → a10.length = p →
      array64 workPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10) =
        (array64 workPtr a0 ⋆
          array64 (workPtr + BitVec.ofNat 64 oPHi) a1 ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) a2 ⋆
          array64 (workPtr + BitVec.ofNat 64 oProb) a3 ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) a4 ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) a5 ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) a6 ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) a7 ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) a8 ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) a9 ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) a10) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 _ha10
    repeat rw [array64_append]
    simp only [List.length_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, mul8_add]
    rfl
  have hJoinPrefix :
      hdrWs ++ pHiWs ++ pBetaWs ++ probWs ++ stWs ++ w2nWs ++ bcWs ++ tcWs ++ rcWs ++ cjWs ++ gWs =
        wWs.take (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10) := by
    dsimp only [hdrWs, pHiWs, pBetaWs, probWs, stWs, w2nWs, bcWs, tcWs, rcWs, cjWs, gWs,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    have hstep : ∀ (xs : List (BitVec 64)) (a b : Nat),
        xs.take a ++ (xs.drop a).take b = xs.take (a + b) := fun xs a b => by
      rw [← List.take_append_drop a (xs.take (a + b)), List.take_take,
        Nat.min_eq_left (Nat.le_add_right a b), List.drop_take]; simp
    simp only [List.drop_drop]
    repeat rw [hstep]
  have hw9 := Nat.le_trans (Nat.le_add_right _ n10) hWordsLe
  have hw8 := Nat.le_trans (Nat.le_add_right _ n9) hw9
  have hw7 := Nat.le_trans (Nat.le_add_right _ n8) hw8
  have hw6 := Nat.le_trans (Nat.le_add_right _ n7) hw7
  have hw5 := Nat.le_trans (Nat.le_add_right _ n6) hw6
  have hw4 := Nat.le_trans (Nat.le_add_right _ n5) hw5
  have hw3 := Nat.le_trans (Nat.le_add_right _ n4) hw4
  have hw2 := Nat.le_trans (Nat.le_add_right _ n3) hw3
  have hw1 := Nat.le_trans (Nat.le_add_right _ n2) hw2
  have hw0 := Nat.le_trans (Nat.le_add_right _ n1) hw1
  have hh0 : hdrWs.length = 8 := List.length_take_of_le hw0
  have hh1 : pHiWs.length = slots := take_drop_len hw1
  have hh2 : pBetaWs.length = slots * p := by
    dsimp only [pBetaWs, r2, r1]; simp only [List.drop_drop]; exact take_drop_len hw2
  have hh3 : probWs.length = 13 := by
    dsimp only [probWs, r3, r2, r1]; simp only [List.drop_drop]; exact take_drop_len hw3
  have hh4 : stWs.length = 24 := by
    dsimp only [stWs, r4, r3, r2, r1]; simp only [List.drop_drop]; exact take_drop_len hw4
  have hh5 : w2nWs.length = 2 * n := by
    dsimp only [w2nWs, r5, r4, r3, r2, r1]; simp only [List.drop_drop]; exact take_drop_len hw5
  have hh6 : bcWs.length = p := by
    dsimp only [bcWs, r6, r5, r4, r3, r2, r1]; simp only [List.drop_drop]; exact take_drop_len hw6
  have hh7 : tcWs.length = n := by
    dsimp only [tcWs, r7, r6, r5, r4, r3, r2, r1]; simp only [List.drop_drop]
    exact take_drop_len hw7
  have hh8 : rcWs.length = n := by
    dsimp only [rcWs, r8, r7, r6, r5, r4, r3, r2, r1]; simp only [List.drop_drop]
    exact take_drop_len hw8
  have hh9 : cjWs.length = p := by
    dsimp only [cjWs, r9, r8, r7, r6, r5, r4, r3, r2, r1]; simp only [List.drop_drop]
    exact take_drop_len hw9
  have hh10 : gWs.length = p := by
    dsimp only [gWs, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    simp only [List.drop_drop]; exact take_drop_len hWordsLe
  have hHdrBytes : bytes64 hdrWs = wBs.take bwenOutHdrBytes := by
    dsimp only [hdrWs, n0]; rw [bytes64_take_eq, hwBytes]; rfl
  refine ⟨hdrWs, pHiWs, pBetaWs, probWs, stWs, w2nWs, bcWs, tcWs, rcWs, cjWs, gWs,
    curBs, stkBs, tailBs, hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10,
    by simp [curBs, hcurB_len], by simp [stkBs, hstkB_len], htailB_len, hHdrBytes, ?_, ?_⟩
  · rw [hSplitBytes, hTakeCur, ← hJoinPrefix,
      hPrefixSplit hdrWs pHiWs pBetaWs probWs stWs w2nWs bcWs tcWs rcWs cjWs gWs
        hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 hh9 hh10]
  · intro hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
      hh' hphi' hpb' hp' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk'
    let prefWs := hdr' ++ pHi' ++ pBeta' ++ prob' ++ st' ++ w2n' ++ bc' ++ tc' ++ rc' ++ cj' ++ g'
    let curB' := cur'.map fun b => UInt8.ofNat b.toNat
    let stkB' := stk'.map fun b => UInt8.ofNat b.toNat
    let wBs' := bytes64 prefWs ++ curB' ++ stkB' ++ tailBs
    have hprefWsL : prefWs.length = n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 := by
      dsimp only [prefWs, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10]
      simp only [List.length_append, hh', hphi', hpb', hp', hst', hw2', hbc', htc', hrc', hcj', hg']
    have hprefL : (bytes64 prefWs).length = oCur := by
      rw [bytes64_length_eq, hprefWsL, hoCur8]
    have hcurBL : curB'.length = stride := by simp [curB', hcur']
    have hstkBL : stkB'.length = (p + 2) * stride := by simp [stkB', hstk']
    have hlen' : wBs'.length = wBs.length := by
      dsimp only [wBs']; simp only [List.length_append, hprefL, hcurBL, hstkBL, htailB_len]
      change oEnd + (wBs.length - oEnd) = wBs.length
      exact Nat.add_sub_of_le hEndLe
    refine ⟨wBs', hlen', ?_, ?_, ?_, ?_⟩
    · dsimp only [wBs', prefWs]
      simp only [bytes64_append, List.append_assoc]
      have h1 : (bytes64 hdr').length = bwenOutHdrBytes := by rw [bytes64_length_eq, hh']; rfl
      rw [← h1, List.take_left]
    · dsimp only [wBs', prefWs]
      simp only [bytes64_append, List.append_assoc]
      have h1 : (bytes64 hdr').length = bwenOutHdrBytes := by rw [bytes64_length_eq, hh']; rfl
      have h2 : (bytes64 pHi').length = 8 * slots := by rw [bytes64_length_eq, hphi']
      rw [← h1, List.drop_left, ← h2, List.take_left]
    · dsimp only [wBs', prefWs]
      simp only [bytes64_append, List.append_assoc]
      have h1 : (bytes64 hdr').length = bwenOutHdrBytes := by rw [bytes64_length_eq, hh']; rfl
      have h2 : (bytes64 pHi').length = 8 * slots := by rw [bytes64_length_eq, hphi']
      have h3 : (bytes64 pBeta').length = 8 * (slots * p) := by rw [bytes64_length_eq, hpb']
      rw [← h1, ← h2, ← List.drop_drop, List.drop_left, List.drop_left, ← h3, List.take_left]
    · have hwBs'Lt : wBs'.length < 2 ^ 64 := hlen' ▸ hw64
      dsimp only [wBs'] at hwBs'Lt ⊢
      rw [bytes_split_at workPtr _ oCur (by simp [hprefL]) hwBs'Lt]
      have hTake1 : (bytes64 prefWs ++ curB' ++ stkB' ++ tailBs).take oCur = bytes64 prefWs := by
        simp only [List.append_assoc]; rw [← hprefL, List.take_left]
      have hDrop1 : (bytes64 prefWs ++ curB' ++ stkB' ++ tailBs).drop oCur =
          curB' ++ stkB' ++ tailBs := by
        simp only [List.append_assoc]; rw [← hprefL, List.drop_left]
      have hrem1Lt : (curB' ++ stkB' ++ tailBs).length < 2 ^ 64 := by
        have hEqL : (bytes64 prefWs ++ curB' ++ stkB' ++ tailBs).length =
            (bytes64 prefWs).length + (curB' ++ stkB' ++ tailBs).length := by
          simp only [List.length_append, Nat.add_assoc]
        exact Nat.lt_of_le_of_lt (hEqL ▸ Nat.le_add_left _ _) hwBs'Lt
      rw [hTake1, hDrop1,
        bytes_split_at (workPtr + BitVec.ofNat 64 oCur) _ stride
          (by simp [hcurBL]) hrem1Lt]
      have hTake2 : (curB' ++ stkB' ++ tailBs).take stride = curB' := by
        simp only [List.append_assoc]; rw [← hcurBL, List.take_left]
      have hDrop2 : (curB' ++ stkB' ++ tailBs).drop stride = stkB' ++ tailBs := by
        simp only [List.append_assoc]; rw [← hcurBL, List.drop_left]
      have hrem2Lt : (stkB' ++ tailBs).length < 2 ^ 64 := by
        have hEq2 : (curB' ++ stkB' ++ tailBs).length =
            curB'.length + (stkB' ++ tailBs).length := by
          simp only [List.length_append, Nat.add_assoc]
        exact Nat.lt_of_le_of_lt (hEq2 ▸ Nat.le_add_left _ _) hrem1Lt
      rw [hTake2, hDrop2, hA1,
        bytes_split_at (workPtr + BitVec.ofNat 64 oStk) _ ((p + 2) * stride)
          (by simp [hstkBL]) hrem2Lt]
      have hTake3 : (stkB' ++ tailBs).take ((p + 2) * stride) = stkB' := by
        rw [← hstkBL, List.take_left]
      have hDrop3 : (stkB' ++ tailBs).drop ((p + 2) * stride) = tailBs := by
        rw [← hstkBL, List.drop_left]
      have hcur64 : cur'.length ≤ 2 ^ 64 :=
        Nat.le_of_lt (hcur'.trans hcurBL.symm ▸
          Nat.lt_of_le_of_lt (by simp [List.length_append]) hrem1Lt)
      have hstk64 : stk'.length ≤ 2 ^ 64 :=
        Nat.le_of_lt (hstk'.trans hstkBL.symm ▸
          Nat.lt_of_le_of_lt (by simp [List.length_append]) hrem2Lt)
      rw [hTake3, hDrop3, hA2,
        bytes_bytes64_eq_array64 workPtr prefWs (by
          rw [← bytes64_length_eq, hprefL]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt hCurLe hw64)),
        hPrefixSplit hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g'
          hh' hphi' hpb' hp' hst' hw2' hbc' htc' hrc' hcj' hg',
        ← bytes_of_array_i8 _ cur' hcur64, ← bytes_of_array_i8 _ stk' hstk64]
      ac_rfl

/-- Shared pure BitVec offset equalities for the 12 work-slab pointers in BOTH
`bwen_l0_card_solve_bytes` (`slotsBV = poolMBV`) AND `bwen_l0_card_path_bytes` (`slotsBV = qBV`). -/
public theorem l0_card_slab_offs_eq {workPtr nBV pBV slotsBV : BitVec 64}
    (_hnM : nBV.toNat ≤ bwenMaxDim) (hpM : pBV.toNat ≤ l0CardMaxP)
    (_hsM : slotsBV.toNat ≤ l0CardMaxP) :
    let n := nBV.toNat
    let p := pBV.toNat
    let slots := slotsBV.toNat
    let stride := bwenAlign8 p
    let oPHi := bwenOutHdrBytes
    let oPBeta := oPHi + slots * 8
    let oProb := oPBeta + slots * p * 8
    let oSt := oProb + bwenAlign8 104
    let oW2n := oSt + bwenAlign8 192
    let oBCand := oW2n + 2 * n * 8
    let oTCand := oBCand + p * 8
    let oRCand := oTCand + n * 8
    let oCj := oRCand + n * 8
    let oG := oCj + p * 8
    let oCur := oG + p * 8
    let oStk := oCur + stride
    workPtr + 64 = workPtr + BitVec.ofNat 64 oPHi ∧
    workPtr + (64 + slotsBV * 8) = workPtr + BitVec.ofNat 64 oPBeta ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8) =
      workPtr + BitVec.ofNat 64 oProb ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64) =
      workPtr + BitVec.ofNat 64 oSt ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64) =
      workPtr + BitVec.ofNat 64 oW2n ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64 +
        2 * nBV * 8) = workPtr + BitVec.ofNat 64 oBCand ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64 +
        2 * nBV * 8 + pBV * 8) = workPtr + BitVec.ofNat 64 oTCand ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64 +
        2 * nBV * 8 + pBV * 8 + nBV * 8) = workPtr + BitVec.ofNat 64 oRCand ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64 +
        2 * nBV * 8 + pBV * 8 + nBV * 8 + nBV * 8) =
      workPtr + BitVec.ofNat 64 oCj ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64 +
        2 * nBV * 8 + pBV * 8 + nBV * 8 + nBV * 8 + pBV * 8) =
      workPtr + BitVec.ofNat 64 oG ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64 +
        2 * nBV * 8 + pBV * 8 + nBV * 8 + nBV * 8 + pBV * 8 + pBV * 8) =
      workPtr + BitVec.ofNat 64 oCur ∧
    workPtr + (64 + slotsBV * 8 + slotsBV * pBV * 8 + 104#64 + 192#64 +
        2 * nBV * 8 + pBV * 8 + nBV * 8 + nBV * 8 + pBV * 8 + pBV * 8 +
        ((pBV + 7) &&& ~~~7)) = workPtr + BitVec.ofNat 64 oStk := by
  dsimp only
  have hp7Lt : pBV.toNat + 7 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 7) (by decide)
  have hStrEq : ((pBV + 7) &&& ~~~(7 : BitVec 64)).toNat = bwenAlign8 pBV.toNat :=
    bwenAlign8_bv_eq pBV hp7Lt
  have mk : ∀ (x : BitVec 64) (a : Nat), x.toNat = (BitVec.ofNat 64 a).toNat →
      workPtr + x = workPtr + BitVec.ofNat 64 a := fun x a h =>
    congrArg (workPtr + ·) (BitVec.eq_of_toNat_eq h)
  have h104 : bwenAlign8 104 = 104 := rfl
  have h192 : bwenAlign8 192 = 192 := rfl
  have h64 : bwenOutHdrBytes = 64 := rfl
  rw [h64, h104, h192]
  refine ⟨rfl, mk _ _ ?_, mk _ _ ?_, mk _ _ ?_, mk _ _ ?_, mk _ _ ?_,
    mk _ _ ?_, mk _ _ ?_, mk _ _ ?_, mk _ _ ?_, mk _ _ ?_, mk _ _ ?_⟩ <;> (
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hStrEq,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod,
      show (64 : BitVec 64).toNat = 64 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      show (2 : BitVec 64).toNat = 2 from rfl])

/-! ## 5. Pool-Insert & Cardinality-Path Invariant Helpers -/

public theorem pool_valid_of_insert_case {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {M p' len0 retLen : Nat} {pHi0 pBeta0 pHi' pBeta' wbWs : List (BitVec 64)} {pHiBit : BitVec 64}
    (hpEq : p' = P.p)
    (hValid0 : UnifiedTopMPoolValid P lam0 mode M (decodePool P.p pHi0 pBeta0 len0))
    (hBox : P.BoxFeas (fun j => f64ValRat (wbWs.getD j.val 0#64)))
    (hCard : CardFeas mode (fun j : Fin P.p => f64ValRat (wbWs.getD j.val 0#64)))
    (hObj : unifiedL0Obj P lam0 (fun j => f64ValRat (wbWs.getD j.val 0#64)) ≤ f64ValRat pHiBit)
    (hCase :
      let pool0 := decodePool p' pHi0 pBeta0 len0
      let pool' := decodePool p' pHi' pBeta' retLen
      let cand : TopMEntry p' :=
        ⟨fun j => f64ValRat (wbWs.getD j.val 0#64), f64ValRat pHiBit⟩
      (∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b) →
      (∀ a b : Nat, a < len0 → b < len0 → a ≠ b → ¬ suppEq (pool0.beta a) (pool0.beta b)) →
      pool' = pool0 ∨
      (∃ idx : Nat, idx < len0 ∧ suppEq cand.beta (pool0.beta idx) ∧
        cand.pHi ≤ pool0.pHi idx ∧ pool' = poolUpdateSameSupp pool0 idx cand) ∨
      ((∀ a : Nat, a < len0 → ¬ suppEq cand.beta (pool0.beta a)) ∧
        (len0 < M ∨ (len0 = M ∧ cand.pHi ≤ pool0.pHi (M - 1))) ∧
        pool' = poolInsertDistinct M pool0 cand)) :
    UnifiedTopMPoolValid P lam0 mode M (decodePool P.p pHi' pBeta' retLen) := by
  subst hpEq
  rcases hCase
      (fun a b hab hb => hValid0.2.2.2 a b hab (by rw [decodePool_len]; exact hb))
      (fun a b ha hb hne =>
        hValid0.2.2.1 a b (by rw [decodePool_len]; exact ha) (by rw [decodePool_len]; exact hb) hne)
    with hSame | ⟨idx, hidx, hsupp, _, hUpd⟩ | ⟨hdist, _, hIns⟩
  · rw [hSame]; exact hValid0
  · rw [hUpd]
    exact unifiedL0_topm_valid_of_update_same_supp hValid0 idx (by rw [decodePool_len]; exact hidx)
      ⟨fun j => f64ValRat (wbWs.getD j.val 0#64), f64ValRat pHiBit⟩ hBox hCard hObj hsupp
  · rw [hIns]
    exact unifiedL0_topm_valid_of_insert_distinct hValid0
      ⟨fun j => f64ValRat (wbWs.getD j.val 0#64), f64ValRat pHiBit⟩ hBox hCard hObj
      (fun a ha => hdist a (by rw [decodePool_len] at ha; exact ha))

public theorem decodeCardMode_path_step {flags : BitVec 64} (h13 : (flags &&& 13#64) = 8#64)
    (q : Nat) : decodeCardMode (flags &&& ~~~8#64) q = .atMost q := by
  unfold decodeCardMode
  have h1 : ((flags &&& ~~~8#64) &&& 1#64) = 0#64 := by
    rw [BitVec.and_assoc, show (~~~8#64 &&& 1#64 : BitVec 64) = 13#64 &&& 1#64 by decide,
      ← BitVec.and_assoc, h13]
    rfl
  rw [h1]; rfl

public theorem unifiedL0_topm_valid_singleton_of_optAt {P : UnifiedProb} {lam0 : RVec P.p}
    {qPrev q : Nat} {tol : Rat} {pHiBit : BitVec 64} {rowWs : List (BitVec 64)}
    (hqLe : qPrev ≤ q)
    (hopt : UnifiedL0CardOptAt P lam0 qPrev tol (f64ValRat pHiBit)
      (fun j => f64ValRat (rowWs.getD j.val 0#64))) :
    UnifiedTopMPoolValid P lam0 (.atMost q) 1 (decodePool P.p [pHiBit] rowWs 1) := by
  refine ⟨by rw [decodePool_len]; exact Nat.le_refl 1,
    fun a ha => ?_, fun a b ha hb hne => ?_, fun a b hab hb => ?_⟩
  · rw [decodePool_len] at ha
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt ha)
    subst ha0
    rw [decodePool_beta (by decide), decodePool_pHi (by decide)]
    have hβ : (fun j : Fin P.p => f64ValRat (rowWs.getD (0 * P.p + j.val) 0#64)) =
        (fun j : Fin P.p => f64ValRat (rowWs.getD j.val 0#64)) := by
      funext j; simp
    rw [hβ]
    exact ⟨hopt.1, Nat.le_trans hopt.2.1 hqLe, hopt.2.2.1⟩
  · rw [decodePool_len] at ha hb
    exact absurd ((Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt ha)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt hb)).symm) hne
  · rw [decodePool_len] at hb
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt hb)
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ hab)
    subst ha0 hb0; exact Rat.le_refl

public theorem path_warm_prev_valid {P : UnifiedProb} {lam0 : RVec P.p}
    {q : Nat} {tol : Rat} {pHiC pBetaC : List (BitVec 64)}
    (hq2 : 2 ≤ q)
    (hFinPrev : PoolWordsFinite P.p (q - 1) pHiC pBetaC)
    (hCertPrev : UnifiedL0CardPathCertified P lam0 (q - 1) tol
      (fun k => f64ValRat (pHiC.getD (k - 1) 0#64))
      (fun k j => f64ValRat (pBetaC.getD ((k - 1) * P.p + j.val) 0#64))) :
    let idx := q - 1
    let pHiPrev := pHiC.getD (idx - 1) 0#64
    let prevRow := (pBetaC.drop ((idx - 1) * P.p)).take P.p
    PoolWordsFinite P.p 1 [pHiPrev] prevRow ∧
    UnifiedTopMPoolValid P lam0 (.atMost q) 1 (decodePool P.p [pHiPrev] prevRow 1) := by
  intro idx pHiPrev prevRow
  have hidx1 : 1 ≤ idx := Nat.le_sub_of_add_le hq2
  have hfPrev := hFinPrev (idx - 1) (n_sub1_lt hidx1)
  have hOptPrev := hCertPrev (q - 1) hidx1 (Nat.le_refl _)
  have hPrevRowOpt :
      UnifiedL0CardOptAt P lam0 (q - 1) tol (f64ValRat pHiPrev)
        (fun j => f64ValRat (prevRow.getD j.val 0#64)) := by
    have hβ : (fun j : Fin P.p => f64ValRat (prevRow.getD j.val 0#64)) =
        (fun j : Fin P.p => f64ValRat (pBetaC.getD ((q - 1 - 1) * P.p + j.val) 0#64)) := by
      funext j; dsimp only [prevRow, idx]; rw [row_take_getD j.isLt]
    rw [hβ]; simpa [pHiPrev, idx] using hOptPrev
  refine ⟨fun a ha => ?_, unifiedL0_topm_valid_singleton_of_optAt (Nat.sub_le q 1) hPrevRowOpt⟩
  have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt ha)
  subst ha0
  refine ⟨by simpa [pHiPrev] using hfPrev.1, fun j => ?_⟩
  dsimp only [prevRow]
  have hfj := hfPrev.2 j
  simpa [row_take_getD j.isLt] using hfj

public theorem path_step_preserve_certified {P : UnifiedProb} {lam0 : RVec P.p}
    {q Q : Nat} {tol : Rat} {pHiC pBetaC pHiC' pBetaC' rowNew : List (BitVec 64)}
    {pHiNew : BitVec 64}
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q)
    (hpHiGet : ∀ r : Nat, pHiC'.getD r 0#64 = if r = q - 1 then pHiNew else pHiC.getD r 0#64)
    (hpBetaGet : ∀ r : Nat, r < Q → ∀ j : Nat, j < P.p →
      pBetaC'.getD (r * P.p + j) 0#64 =
        if r = q - 1 then rowNew.getD j 0#64 else pBetaC.getD (r * P.p + j) 0#64)
    (hFinPrev : PoolWordsFinite P.p (q - 1) pHiC pBetaC)
    (hCertPrev : UnifiedL0CardPathCertified P lam0 (q - 1) tol
      (fun k => f64ValRat (pHiC.getD (k - 1) 0#64))
      (fun k j => f64ValRat (pBetaC.getD ((k - 1) * P.p + j.val) 0#64)))
    (hFin1 : PoolWordsFinite P.p 1 [pHiNew] rowNew)
    (hInv1 : UnifiedL0TopMPoolInv P lam0 (.atMost q) 1 (decodePool P.p [pHiNew] rowNew 1) tol []) :
    PoolWordsFinite P.p q pHiC' pBetaC' ∧
    UnifiedL0CardPathCertified P lam0 q tol
      (fun k => f64ValRat (pHiC'.getD (k - 1) 0#64))
      (fun k j => f64ValRat (pBetaC'.getD ((k - 1) * P.p + j.val) 0#64)) := by
  have hOptQ := unifiedL0_topm_m1_atMost_opt hInv1 (by rw [decodePool_len])
  rw [decodePool_pHi (by decide), decodePool_beta (by decide)] at hOptQ
  have hOptQ' : UnifiedL0CardOptAt P lam0 q tol (f64ValRat pHiNew)
      (fun j => f64ValRat (rowNew.getD j.val 0#64)) := by
    have hβ : (fun j : Fin P.p => f64ValRat (rowNew.getD (0 * P.p + j.val) 0#64)) =
        (fun j : Fin P.p => f64ValRat (rowNew.getD j.val 0#64)) := by
      funext j; simp
    simpa [hβ] using hOptQ
  have hqm1Q : q - 1 < Q := Nat.lt_of_lt_of_le (n_sub1_lt hq1) hqQ
  refine ⟨fun a ha => ?_, fun k hk1 hk2 => ?_⟩
  · by_cases haIdx : a = q - 1
    · subst haIdx
      have hf0 := hFin1 0 (by decide)
      refine ⟨by rw [hpHiGet]; simp; exact hf0.1, fun j => ?_⟩
      rw [hpBetaGet (q - 1) hqm1Q j.val j.isLt]
      simp only [↓reduceIte]
      have hfj := hf0.2 j; simpa using hfj
    · have haPrev : a < q - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt ha) haIdx
      have hfPrev := hFinPrev a haPrev
      refine ⟨by rw [hpHiGet]; simp [haIdx]; exact hfPrev.1, fun j => ?_⟩
      rw [hpBetaGet a (Nat.lt_of_lt_of_le ha hqQ) j.val j.isLt]
      simp only [haIdx, ↓reduceIte]; exact hfPrev.2 j
  · by_cases hkQ : k = q
    · subst hkQ
      have hpE : pHiC'.getD (k - 1) 0#64 = pHiNew := by rw [hpHiGet]; simp
      have hβE : (fun j : Fin P.p => f64ValRat (pBetaC'.getD ((k - 1) * P.p + j.val) 0#64)) =
          (fun j : Fin P.p => f64ValRat (rowNew.getD j.val 0#64)) := by
        funext j; rw [hpBetaGet (k - 1) hqm1Q j.val j.isLt]; simp
      dsimp only; rw [hpE, hβE]; exact hOptQ'
    · have hkLt : k < q := Nat.lt_of_le_of_ne hk2 hkQ
      have hkPrev : k ≤ q - 1 := Nat.le_sub_one_of_lt hkLt
      have hne : k - 1 ≠ q - 1 := fun h => hkQ (by
        have h1 := congrArg (· + 1) h
        rwa [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hq1] at h1)
      have hpE : pHiC'.getD (k - 1) 0#64 = pHiC.getD (k - 1) 0#64 := by rw [hpHiGet]; simp [hne]
      have hβE : (fun j : Fin P.p => f64ValRat (pBetaC'.getD ((k - 1) * P.p + j.val) 0#64)) =
          (fun j : Fin P.p => f64ValRat (pBetaC.getD ((k - 1) * P.p + j.val) 0#64)) := by
        funext j
        rw [hpBetaGet (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) (Nat.lt_of_lt_of_le hkLt hqQ))
          j.val j.isLt]
        simp [hne]
      dsimp only; rw [hpE, hβE]; exact hCertPrev k hk1 hkPrev

#assert_std3 l0_card_work_slab_split
#assert_std3 l0_card_slab_offs_eq
#assert_std3 pool_valid_of_insert_case
#assert_std3 path_step_preserve_certified

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
