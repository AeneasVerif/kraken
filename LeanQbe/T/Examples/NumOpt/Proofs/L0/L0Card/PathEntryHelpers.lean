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

/-! ## 1. Byte/Word Framing & Buffer Splitters -/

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
  have h1 := eq_append_At a (bs.take k) (bs.drop k) (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1
  exact h1

public theorem bytes_bytes64_eq_array64 (a : BitVec 64) (ws : List (BitVec 64))
    (hfit : 8 * ws.length ≤ 2 ^ 64 := by omega) :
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
    rw [List.take_append, h8, show 8 * (k + 1) - 8 = 8 * k by omega,
      List.take_of_length_le (l := Int.toBytes 8 w.toInt) (by omega), bytes64_take_eq tl k]

public theorem bytes_eq_array_i8 (a : BitVec 64) (bs : List UInt8)
    (h64 : bs.length ≤ 2 ^ 64 := by omega) :
    bytes a bs = array (t := i8) a (bs.map fun b => BitVec.ofNat 8 b.toNat) := by
  induction bs generalizing a with
  | nil => rw [List.map_nil, bytes_nil, array_nil]
  | cons b tl ih =>
    rw [List.map_cons, array_i8_cons, ← ih (a + 1) (by simp at h64; omega)]
    have h1 : bytes a (b :: tl) = (bytes a [b] ⋆ bytes (a + 1) tl) :=
      eq_append_At a [b] tl (by simp at h64 ⊢; omega)
    rw [h1]; congr 1
    have h2 : Int.toBytes 1 (BitVec.ofNat 8 b.toNat).toInt = [b] := by
      cases b with | ofBitVec bv =>
      simp only [Int.toBytes, List.cons.injEq, and_true]
      apply congrArg UInt8.ofBitVec; apply BitVec.eq_of_toNat_eq
      have hbv : bv.toNat < 256 := bv.isLt
      have hti : (bv.toInt.take 8).toNat = bv.toNat := by
        simp only [Int.take, BitVec.toInt_eq_toNat_cond]; split <;> omega
      simp [hti]
    unfold bytes; exact congrArg (fun l => Eq (l.At a)) h2.symm

public theorem bytes_of_array_i8 (a : BitVec 64) (xs : List (BitVec 8))
    (h64 : xs.length ≤ 2 ^ 64 := by omega) :
    array (t := i8) a xs = bytes a (xs.map fun b => UInt8.ofNat b.toNat) := by
  rw [bytes_eq_array_i8 a _ (by simp; omega)]; congr 1
  rw [List.map_map]; symm
  refine List.map_id'' (fun b => ?_) xs
  apply BitVec.eq_of_toNat_eq; simp

public theorem bytes_to_array64_of_mod8 {a : BitVec 64} {bs : List UInt8}
    (hmod : bs.length % 8 = 0) (h64 : bs.length ≤ 2 ^ 64 := by omega) :
    ∃ ws : List (BitVec 64), ws.length = bs.length / 8 ∧ bytes64 ws = bs ∧
      bytes a bs = array64 a ws := by
  obtain ⟨ws, hlen, hws⟩ := GrindCheckers.Common.exists_words64 (bs.length / 8) bs (by omega)
  exact ⟨ws, hlen, hws, by rw [← hws, bytes_bytes64_eq_array64 a ws (by omega)]⟩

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
  obtain ⟨hw0, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr)
    (bs := wBs.take 64) (by simp [Nat.min_eq_left hwGe64]) (by simp; omega)
  refine ⟨hw0, by simp [Nat.min_eq_left hwGe64] at hL; exact hL, hB, ?_⟩
  rw [bytes_split_at workPtr wBs 64 hwGe64 (by omega), hA]

public theorem rejoin_work_hdr64 {workPtr : BitVec 64} {wBs : List UInt8}
    {hdr : List (BitVec 64)} (hL : hdr.length = 8) (hwGe64 : 64 ≤ wBs.length)
    (hw60 : wBs.length < 2 ^ 60) :
    let wBs' := bytes64 hdr ++ wBs.drop 64
    wBs'.length = wBs.length ∧
    bytes workPtr wBs' = (array64 workPtr hdr ⋆ bytes (workPtr + 64#64) (wBs.drop 64)) := by
  have h64 : (bytes64 hdr).length = 64 := by rw [bytes64_length_eq, hL]
  have hlen' : (bytes64 hdr ++ wBs.drop 64).length = wBs.length := by
    rw [List.length_append, h64, List.length_drop]; omega
  refine ⟨hlen', ?_⟩
  rw [bytes_split_at workPtr _ 64 (by omega) (by omega),
    show (bytes64 hdr ++ wBs.drop 64).take 64 = bytes64 hdr by rw [← h64, List.take_left],
    show (bytes64 hdr ++ wBs.drop 64).drop 64 = wBs.drop 64 by rw [← h64, List.drop_left],
    bytes_bytes64_eq_array64 workPtr hdr (by omega)]

public theorem split_work_tmp_prob {workPtr : BitVec 64} {wBs : List UInt8}
    (hwGe168 : 168 ≤ wBs.length) (hw60 : wBs.length < 2 ^ 60) :
    ∃ tmpProb0 : List (BitVec 64), tmpProb0.length = 13 ∧
      bytes64 tmpProb0 = (wBs.drop 64).take 104 ∧
      bytes (workPtr + 64#64) (wBs.drop 64) =
        (array64 (workPtr + 64#64) tmpProb0 ⋆ bytes (workPtr + 168#64) (wBs.drop 168)) := by
  obtain ⟨tw, hL, hB, hA⟩ := bytes_to_array64_of_mod8 (a := workPtr + 64#64)
    (bs := (wBs.drop 64).take 104)
    (by simp [Nat.min_eq_left (by omega : 104 ≤ wBs.length - 64)]) (by simp; omega)
  refine ⟨tw, by simp [Nat.min_eq_left (by omega : 104 ≤ wBs.length - 64)] at hL; exact hL,
    hB, ?_⟩
  rw [bytes_split_at (workPtr + 64#64) (wBs.drop 64) 104 (by simp; omega)
    (by simp; omega), hA, List.drop_drop]
  have h168 : workPtr + 64#64 + BitVec.ofNat 64 104 = workPtr + 168#64 := by bv_omega
  rw [h168]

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
    simp only [List.length_append, h1, h2, List.length_drop]; omega
  refine ⟨hlen', ?_, ?_⟩
  · have h64 : bwenOutHdrBytes = (bytes64 hdr).length := by rw [h1]; rfl
    rw [List.append_assoc, h64, List.take_left]
  · rw [bytes_split_at workPtr _ 64 (by omega) (by omega)]
    have ht1 : (bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168).take 64 = bytes64 hdr := by
      rw [List.append_assoc, ← h1, List.take_left]
    have hd1 : (bytes64 hdr ++ bytes64 tmpP ++ wBs.drop 168).drop 64 =
        bytes64 tmpP ++ wBs.drop 168 := by
      rw [List.append_assoc, ← h1, List.drop_left]
    rw [ht1, hd1,
      bytes_split_at (workPtr + 64#64) (bytes64 tmpP ++ wBs.drop 168) 104
        (by simp [h2]) (by simp [h2]; omega),
      ← h2, List.take_left, List.drop_left, h2,
      bytes_bytes64_eq_array64 workPtr hdr (by omega),
      bytes_bytes64_eq_array64 (workPtr + 64#64) tmpP (by omega)]
    have h168 : workPtr + 64#64 + BitVec.ofNat 64 104 = workPtr + 168#64 := by bv_omega
    rw [h168]; ac_rfl

public theorem split_cfg_hdr4 {cfgPtr : BitVec 64} {cBs : List UInt8}
    (hcGe32 : 32 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0) (hc60 : cBs.length < 2 ^ 60) :
    ∃ cws : List (BitVec 64), cws.length = cBs.length / 8 ∧ 4 ≤ cws.length ∧
      bytes64 cws = cBs ∧
      bytes cfgPtr cBs =
        (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
          array64 (cfgPtr + 32#64) (cws.drop 4)) := by
  obtain ⟨cws, hcwsL, hcwsB, hCarr⟩ := bytes_to_array64_of_mod8 (a := cfgPtr) hcMod8 (by omega)
  have hcwsGe4 : 4 ≤ cws.length := by omega
  refine ⟨cws, hcwsL, hcwsGe4, hcwsB, ?_⟩
  rw [hCarr, array64_split_at cfgPtr cws 4 hcwsGe4]
  have htk4 : cws.take 4 =
      [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] := by
    rcases cws with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _⟩⟩⟩⟩
    · simp at hcwsGe4
    · simp at hcwsGe4
    · simp at hcwsGe4
    · simp at hcwsGe4
    · rfl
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
    (hX : ∀ i j, P'.X i j = P.X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
    (hy : ∀ i, P'.y i = P.y ⟨i.val, by omega⟩)
    (hc : ∀ j, P'.lamPos j = P.lamPos ⟨j.val, by omega⟩ ∧
          P'.lamNeg j = P.lamNeg ⟨j.val, by omega⟩ ∧
          P'.rho j = P.rho ⟨j.val, by omega⟩ ∧
          P'.lo j = P.lo ⟨j.val, by omega⟩ ∧
          P'.hi j = P.hi ⟨j.val, by omega⟩)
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
  have h1 : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat ≤ pws.length := by
    split at hsz <;> omega
  refine ⟨by rw [hxW]; simp; omega, by rw [hyW]; simp; omega, by rw [hlpW]; simp; omega,
    by rw [hlnW]; simp; omega, by rw [hrhoW]; simp; omega, by rw [hloW]; simp; omega,
    by rw [hhiW]; simp; omega, fun hgp _ => ?_⟩
  rcases hgPos hgp with ⟨_, _, _, hgP, hgK, hgW⟩
  simp only [hgp, ↓reduceIte] at hsz
  have ha1 : (ps.nGroups.toNat + 1) * 4 ≤ bwenAlign8 ((ps.nGroups.toNat + 1) * 4) := by
    unfold bwenAlign8; omega
  have ha2 : ps.nGroups.toNat * 4 ≤ bwenAlign8 (ps.nGroups.toNat * 4) := by
    unfold bwenAlign8; omega
  have hm1 : bwenAlign8 ((ps.nGroups.toNat + 1) * 4) % 8 = 0 := by unfold bwenAlign8; omega
  have hm2 : bwenAlign8 (ps.nGroups.toNat * 4) % 8 = 0 := by unfold bwenAlign8; omega
  have hle1 : bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8 ≤
      pws.length - (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat) := by omega
  have hle2 : bwenAlign8 (ps.nGroups.toNat * 4) / 8 ≤
      pws.length - (8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat +
        bwenAlign8 ((ps.nGroups.toNat + 1) * 4) / 8) := by omega
  refine ⟨by rw [hgP]; simp [unpackU64ToU32_length]; omega,
    by rw [hgK]; simp [unpackU64ToU32_length]; omega,
    by rw [hgW]; simp; omega⟩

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
    have hne : k.val ≠ j := by omega
    simp [hne]
  have hOr : finCount (fun k : Fin p => (decide (k.val < j + 1)) && f k) =
      finCount (fun k : Fin p =>
        ((decide (k.val < j)) && f k) || ((decide (k.val = j)) && f k)) :=
    finCount_congr fun k => by
      by_cases h1 : k.val < j
      · have h2 : k.val < j + 1 := by omega
        have h3 : k.val ≠ j := by omega
        simp [h1, h2, h3]
      · by_cases h2 : k.val = j
        · have h3 : k.val < j + 1 := by omega
          simp [h2]
        · have h3 : ¬(k.val < j + 1) := by omega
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
    simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega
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

public theorem array64_slot_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {Q : Nat} {aBV : BitVec 64}
    (hlen : ws.length = Q) (ha : aBV.toNat < Q) (hQ : Q ≤ l0CardMaxP) :
    array64 base ws =
      (array64 (base + aBV * 8#64) [ws.getD aBV.toNat 0#64] ⋆
        (array64 base (ws.take aBV.toNat) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat + 1))) (ws.drop (aBV.toNat + 1)))) := by
  unfold l0CardMaxP at hQ
  have haddr : base + BitVec.ofNat 64 (8 * aBV.toNat) = base + aBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * aBV.toNat) + BitVec.ofNat 64 8 =
        base + BitVec.ofNat 64 (8 * (aBV.toNat + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have htake1 : (ws.drop aBV.toNat).take 1 = [ws.getD aBV.toNat 0#64] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    have hi0 : i = 0 := by simp at hi2; omega
    subst hi0
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : aBV.toNat < ws.length),
      Option.getD_some]
  rw [array64_split_at base ws aBV.toNat (by omega),
    array64_split_at (base + BitVec.ofNat 64 (8 * aBV.toNat)) (ws.drop aBV.toNat) 1
      (by simp; omega),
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
  have hlen' : (ws.set aBV.toNat v).length = Q := by simp [hlen]
  refine ⟨hlen', fun r => list_set_getD_eq ws 0#64 aBV.toNat r v (by omega), ?_⟩
  symm
  have hsp := array64_slot_split_eq (base := base) (ws := ws.set aBV.toNat v) hlen' ha hQ
  have hv : (ws.set aBV.toNat v).getD aBV.toNat 0#64 = v := by
    rw [list_set_getD_eq ws 0#64 aBV.toNat aBV.toNat v (by omega)]; simp
  have htk : (ws.set aBV.toNat v).take aBV.toNat = ws.take aBV.toNat := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_take, List.length_take, List.length_set] at hi1 hi2 ⊢
    rw [List.getElem_set_ne (by omega)]
  have hdr : (ws.set aBV.toNat v).drop (aBV.toNat + 1) = ws.drop (aBV.toNat + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_drop, List.length_drop, List.length_set] at hi1 hi2 ⊢
    rw [List.getElem_set_ne (by omega)]
  rw [hv, htk, hdr] at hsp
  exact hsp

public theorem array64_row_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {M p : Nat} {aBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (ha : aBV.toNat < M) (hpEq : pBV.toNat = p)
    (hM : M ≤ l0CardMaxP) (hp : p ≤ l0CardMaxP) :
    array64 base ws =
      (array64 (base + aBV * pBV * 8#64) ((ws.drop (aBV.toNat * p)).take p) ⋆
        (array64 base (ws.take (aBV.toNat * p)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)))
           (ws.drop (aBV.toNat * p + p)))) := by
  have h1 : aBV.toNat * p ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length := by
    rw [hlen, show aBV.toNat * p + p = (aBV.toNat + 1) * p from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right p ha
  have hlt : aBV.toNat * p < 2 ^ 29 := by
    unfold l0CardMaxP at hM hp
    have := Nat.mul_le_mul (by omega : aBV.toNat ≤ 16384) hp; omega
  have haddr : base + BitVec.ofNat 64 (8 * (aBV.toNat * p)) = base + aBV * pBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxP at hM hp
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (aBV.toNat * p)) + BitVec.ofNat 64 (8 * p) =
        base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxP at hM hp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at base ws (aBV.toNat * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (aBV.toNat * p)))
      (ws.drop (aBV.toNat * p)) p (by simp; omega),
    List.drop_drop, haddr2, haddr]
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
  have hpm1 : (posBV - 1#64).toNat = posBV.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have h1 : (posBV.toNat - 1) * p ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right p (by omega)
  have h2 : (posBV.toNat - 1) * p + p = posBV.toNat * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show posBV.toNat - 1 + 1 = posBV.toNat by omega]
  have h3 : posBV.toNat * p + p ≤ ws.length := by
    rw [hlen, show posBV.toNat * p + p = (posBV.toNat + 1) * p from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right p hposM
  have hlt : posBV.toNat * p < 2 ^ 29 := by
    unfold l0CardMaxP at hM hp
    have := Nat.mul_le_mul (by omega : posBV.toNat ≤ 16384) hp; omega
  have hlt1 : (posBV.toNat - 1) * p < 2 ^ 29 := by
    have := Nat.mul_le_mul_right p (Nat.sub_le posBV.toNat 1); omega
  have haddr_lo :
      base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)) =
        base + (posBV - 1#64) * pBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxP at hM hp
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq, hpm1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr_hi :
      base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)) + BitVec.ofNat 64 (8 * p) =
        base + posBV * pBV * 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxP at hM hp
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr_tail :
      base + posBV * pBV * 8#64 + BitVec.ofNat 64 (8 * p) =
        base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxP at hM hp
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at base ws ((posBV.toNat - 1) * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)))
      (ws.drop ((posBV.toNat - 1) * p)) p (by simp; omega),
    List.drop_drop, h2, haddr_hi,
    array64_split_at (base + posBV * pBV * 8#64) (ws.drop (posBV.toNat * p)) p (by simp; omega),
    List.drop_drop, haddr_tail, haddr_lo]
  ac_rfl

public theorem row_take_len {ws : List (BitVec 64)} {M p a : Nat}
    (hlen : ws.length = M * p) (ha : a < M) :
    ((ws.drop (a * p)).take p).length = p := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : a * p + p = (a + 1) * p := (Nat.succ_mul a p).symm
  have h2 : (a + 1) * p ≤ M * p := Nat.mul_le_mul_right p ha
  omega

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
  have h1 : aBV.toNat * p ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length := by
    rw [hlen, show aBV.toNat * p + p = (aBV.toNat + 1) * p from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right p ha
  have hlen' :
      (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).length = M * p := by
    simp only [List.length_append, List.length_take, List.length_drop, hrow, hlen]; omega
  refine ⟨hlen', ?_, ?_⟩
  · intro r hr j hj
    have hlt1 : (ws.take (aBV.toNat * p)).length = aBV.toNat * p := by simp; omega
    by_cases hlt : r < aBV.toNat
    · have hidx : r * p + j < aBV.toNat * p := by
        have : (r + 1) * p ≤ aBV.toNat * p := Nat.mul_le_mul_right p hlt
        rw [Nat.succ_mul] at this; omega
      have hne : r ≠ aBV.toNat := by omega
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by simp; omega : r * p + j < (ws.take (aBV.toNat * p) ++ rowNew).length),
        List.getElem?_append_left (by omega : r * p + j < (ws.take (aBV.toNat * p)).length),
        List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : r = aBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega :
            aBV.toNat * p + j < (ws.take (aBV.toNat * p) ++ rowNew).length),
          List.getElem?_append_right (by omega :
            (ws.take (aBV.toNat * p)).length ≤ aBV.toNat * p + j),
          hlt1, show aBV.toNat * p + j - aBV.toNat * p = j by omega]
      · have hgt : aBV.toNat < r := by omega
        have hge : aBV.toNat * p + p ≤ r * p + j := by
          have : (aBV.toNat + 1) * p ≤ r * p := Nat.mul_le_mul_right p hgt
          rw [Nat.succ_mul] at this; omega
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega :
            (ws.take (aBV.toNat * p) ++ rowNew).length ≤ r * p + j),
          List.length_append, hlt1, hrow, List.getElem?_drop,
          show aBV.toNat * p + p + (r * p + j - (aBV.toNat * p + p)) = r * p + j by omega]
  · symm
    have hsp := array64_row_split_eq (base := base)
      (ws := ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p))
      hlen' ha hpEq hM hp
    have hlt1 : (ws.take (aBV.toNat * p)).length = aBV.toNat * p := by simp; omega
    have htake : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).take
        (aBV.toNat * p) = ws.take (aBV.toNat * p) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hmid : ((ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p)).take p = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p + p) = ws.drop (aBV.toNat * p + p) := by
      rw [List.drop_append_of_le_length (by simp; omega),
        List.drop_of_length_le (by simp; omega), List.nil_append]
    rw [htake, hmid, hdrop] at hsp
    exact hsp

public theorem array64_take_adj_merge {base : BitVec 64} {ws : List (BitVec 64)}
    {Q p : Nat} {idxBV pBV : BitVec 64}
    (hlen : ws.length = Q * p) (h0 : 0 < idxBV.toNat) (hQ : idxBV.toNat < Q)
    (hpEq : pBV.toNat = p) (hQMax : Q ≤ l0CardMaxP) (hpMax : p ≤ l0CardMaxP) :
    (array64 base (ws.take ((idxBV.toNat - 1) * p)) ⋆
      array64 (base + (idxBV - 1#64) * pBV * 8#64) ((ws.drop ((idxBV.toNat - 1) * p)).take p)) =
      array64 base (ws.take (idxBV.toNat * p)) := by
  have hpm1 : (idxBV - 1#64).toNat = idxBV.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have h1 : (idxBV.toNat - 1) * p ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right p (by omega)
  have h2 : (idxBV.toNat - 1) * p + p = idxBV.toNat * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show idxBV.toNat - 1 + 1 = idxBV.toNat by omega]
  have hlt1 : (idxBV.toNat - 1) * p < 2 ^ 29 := by
    unfold l0CardMaxP at hQMax hpMax
    have := Nat.mul_le_mul (by omega : idxBV.toNat - 1 ≤ 16384) hpMax; omega
  have haddr : base + BitVec.ofNat 64 (8 * ((idxBV.toNat - 1) * p)) =
      base + (idxBV - 1#64) * pBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxP at hQMax hpMax
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq, hpm1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hstep : ws.take ((idxBV.toNat - 1) * p) ++ (ws.drop ((idxBV.toNat - 1) * p)).take p =
      ws.take (idxBV.toNat * p) := by
    rw [← h2, ← List.take_append_drop ((idxBV.toNat - 1) * p) (ws.take ((idxBV.toNat - 1) * p + p)),
      List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take]
    simp
  rw [← hstep, array64_append, List.length_take_of_le h1, haddr]

/-! ## 4. Unified Bidirectional Work-Slab Split & Pointer Offsets -/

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
  have hEndLe : oEnd ≤ wBs.length := by omega
  have h104 : bwenAlign8 104 = 104 := rfl
  have h192 : bwenAlign8 192 = 192 := rfl
  have h64 : bwenOutHdrBytes = 64 := rfl
  obtain ⟨wWs, hwWsL, hwBytes, _⟩ := bytes_to_array64_of_mod8 (a := workPtr) hwMod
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
  have hcurB_len : curBytes.length = stride := by simp [curBytes]; omega
  have hstkB_len : stkBytes.length = (p + 2) * stride := by simp [stkBytes]; omega
  have htailB_len : tailBs.length = wBs.length - oEnd := by simp [tailBs]
  let curBs := curBytes.map fun b => BitVec.ofNat 8 b.toNat
  let stkBs := stkBytes.map fun b => BitVec.ofNat 8 b.toNat
  have hoCur8 : 8 * (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10) = oCur := by
    dsimp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, oCur, oG, oCj, oRCand, oTCand,
      oBCand, oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]
    rw [h104, h192]; omega
  have hA1 : workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride =
      workPtr + BitVec.ofNat 64 oStk := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hA2 : workPtr + BitVec.ofNat 64 oStk + BitVec.ofNat 64 ((p + 2) * stride) =
      workPtr + BitVec.ofNat 64 oEnd := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSplitBytes : bytes workPtr wBs =
      (bytes workPtr (wBs.take oCur) ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curBs ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkBs ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailBs) := by
    rw [bytes_split_at workPtr wBs oCur (by omega) (by omega),
      bytes_split_at (workPtr + BitVec.ofNat 64 oCur) (wBs.drop oCur) stride
        (by simp; omega) (by simp; omega),
      bytes_split_at (workPtr + BitVec.ofNat 64 oCur + BitVec.ofNat 64 stride)
        ((wBs.drop oCur).drop stride) ((p + 2) * stride)
        (by simp; omega) (by simp; omega)]
    simp only [List.drop_drop]
    rw [hA1, hA2]
    dsimp only [curBs, stkBs]
    rw [← bytes_eq_array_i8 _ curBytes (by omega), ← bytes_eq_array_i8 _ stkBytes (by omega)]
    dsimp only [curBytes, stkBytes, tailBs, oStk, oEnd]
    ac_rfl
  have hTakeCur : bytes workPtr (wBs.take oCur) =
      array64 workPtr (wWs.take (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10)) := by
    rw [← bytes_bytes64_eq_array64 workPtr _ (by simp; omega)]; congr 1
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
      ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10
    repeat rw [array64_append]
    simp only [List.length_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]
    have hEq1 : 8 * 8 = oPHi := rfl
    have hEq2 : 8 * (8 + slots) = oPBeta := by dsimp only [oPBeta, oPHi, bwenOutHdrBytes]; omega
    have hEq3 : 8 * (8 + slots + slots * p) = oProb := by
      dsimp only [oProb, oPBeta, oPHi, bwenOutHdrBytes]; omega
    have hEq4 : 8 * (8 + slots + slots * p + 13) = oSt := by
      dsimp only [oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]; rw [h104]; omega
    have hEq5 : 8 * (8 + slots + slots * p + 13 + 24) = oW2n := by
      dsimp only [oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]; rw [h104, h192]; omega
    have hEq6 : 8 * (8 + slots + slots * p + 13 + 24 + 2 * n) = oBCand := by
      dsimp only [oBCand, oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]; rw [h104, h192]; omega
    have hEq7 : 8 * (8 + slots + slots * p + 13 + 24 + 2 * n + p) = oTCand := by
      dsimp only [oTCand, oBCand, oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]
      rw [h104, h192]; omega
    have hEq8 : 8 * (8 + slots + slots * p + 13 + 24 + 2 * n + p + n) = oRCand := by
      dsimp only [oRCand, oTCand, oBCand, oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]
      rw [h104, h192]; omega
    have hEq9 : 8 * (8 + slots + slots * p + 13 + 24 + 2 * n + p + n + n) = oCj := by
      dsimp only [oCj, oRCand, oTCand, oBCand, oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]
      rw [h104, h192]; omega
    have hEq10 : 8 * (8 + slots + slots * p + 13 + 24 + 2 * n + p + n + n + p) = oG := by
      dsimp only [oG, oCj, oRCand, oTCand, oBCand, oW2n, oSt, oProb, oPBeta, oPHi, bwenOutHdrBytes]
      rw [h104, h192]; omega
    rw [hEq1, hEq2, hEq3, hEq4, hEq5, hEq6, hEq7, hEq8, hEq9, hEq10]
  have hJoinPrefix :
      hdrWs ++ pHiWs ++ pBetaWs ++ probWs ++ stWs ++ w2nWs ++ bcWs ++ tcWs ++ rcWs ++ cjWs ++ gWs =
        wWs.take (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10) := by
    dsimp only [hdrWs, pHiWs, pBetaWs, probWs, stWs, w2nWs, bcWs, tcWs, rcWs, cjWs, gWs,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    have hstep : ∀ (xs : List (BitVec 64)) (a b : Nat),
        xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
      intro xs a b
      rw [← List.take_append_drop a (xs.take (a + b)), List.take_take,
        Nat.min_eq_left (Nat.le_add_right a b), List.drop_take]
      simp
    simp only [List.drop_drop]
    repeat rw [hstep]
  have hh0 : hdrWs.length = 8 := by simp [hdrWs, n0]; omega
  have hh1 : pHiWs.length = slots := by simp [pHiWs, r1, n1]; omega
  have hh2 : pBetaWs.length = slots * p := by simp [pBetaWs, r2, r1, n2]; omega
  have hh3 : probWs.length = 13 := by simp [probWs, r3, r2, r1, n3]; omega
  have hh4 : stWs.length = 24 := by simp [stWs, r4, r3, r2, r1, n4]; omega
  have hh5 : w2nWs.length = 2 * n := by simp [w2nWs, r5, r4, r3, r2, r1, n5]; omega
  have hh6 : bcWs.length = p := by simp [bcWs, r6, r5, r4, r3, r2, r1, n6]; omega
  have hh7 : tcWs.length = n := by simp [tcWs, r7, r6, r5, r4, r3, r2, r1, n7]; omega
  have hh8 : rcWs.length = n := by simp [rcWs, r8, r7, r6, r5, r4, r3, r2, r1, n8]; omega
  have hh9 : cjWs.length = p := by simp [cjWs, r9, r8, r7, r6, r5, r4, r3, r2, r1, n9]; omega
  have hh10 : gWs.length = p := by simp [gWs, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, n10]; omega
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
    have hprefL : (bytes64 prefWs).length = oCur := by
      rw [bytes64_length_eq]; dsimp only [prefWs]
      simp only [List.length_append, hh', hphi', hpb', hp', hst', hw2', hbc', htc', hrc',
        hcj', hg']
      omega
    have hcurBL : curB'.length = stride := by simp [curB', hcur']
    have hstkBL : stkB'.length = (p + 2) * stride := by simp [stkB', hstk']
    have hlen' : wBs'.length = wBs.length := by
      dsimp only [wBs']; simp only [List.length_append, hprefL, hcurBL, hstkBL, htailB_len]
      omega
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
      rw [show bwenOutHdrBytes + 8 * slots = (bytes64 hdr').length + (bytes64 pHi').length by omega,
        ← List.drop_drop, List.drop_left, List.drop_left, ← h3, List.take_left]
    · dsimp only [wBs']
      rw [bytes_split_at workPtr _ oCur (by simp [hprefL, hcurBL, hstkBL, htailB_len])
            (by simp [hprefL, hcurBL, hstkBL, htailB_len]; omega)]
      have hTake1 : (bytes64 prefWs ++ curB' ++ stkB' ++ tailBs).take oCur = bytes64 prefWs := by
        simp only [List.append_assoc]; rw [← hprefL, List.take_left]
      have hDrop1 : (bytes64 prefWs ++ curB' ++ stkB' ++ tailBs).drop oCur =
          curB' ++ stkB' ++ tailBs := by
        simp only [List.append_assoc]; rw [← hprefL, List.drop_left]
      rw [hTake1, hDrop1,
        bytes_split_at (workPtr + BitVec.ofNat 64 oCur) _ stride
          (by simp [hcurBL, hstkBL, htailB_len]) (by simp [hcurBL, hstkBL, htailB_len]; omega)]
      have hTake2 : (curB' ++ stkB' ++ tailBs).take stride = curB' := by
        simp only [List.append_assoc]; rw [← hcurBL, List.take_left]
      have hDrop2 : (curB' ++ stkB' ++ tailBs).drop stride = stkB' ++ tailBs := by
        simp only [List.append_assoc]; rw [← hcurBL, List.drop_left]
      rw [hTake2, hDrop2, hA1,
        bytes_split_at (workPtr + BitVec.ofNat 64 oStk) _ ((p + 2) * stride)
          (by simp [hstkBL, htailB_len]) (by simp [hstkBL, htailB_len]; omega)]
      have hTake3 : (stkB' ++ tailBs).take ((p + 2) * stride) = stkB' := by
        rw [← hstkBL, List.take_left]
      have hDrop3 : (stkB' ++ tailBs).drop ((p + 2) * stride) = tailBs := by
        rw [← hstkBL, List.drop_left]
      rw [hTake3, hDrop3, hA2,
        bytes_bytes64_eq_array64 workPtr prefWs (by rw [← bytes64_length_eq]; omega),
        hPrefixSplit hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g'
          hh' hphi' hpb' hp' hst' hw2' hbc' htc' hrc' hcj' hg',
        ← bytes_of_array_i8 _ cur' (by omega), ← bytes_of_array_i8 _ stk' (by omega)]
      ac_rfl

/-- Shared pure BitVec offset equalities for the 12 work-slab pointers in BOTH
`bwen_l0_card_solve_bytes` (`slotsBV = poolMBV`) AND `bwen_l0_card_path_bytes` (`slotsBV = qBV`). -/
public theorem l0_card_slab_offs_eq {workPtr nBV pBV slotsBV : BitVec 64}
    (hnM : nBV.toNat ≤ bwenMaxDim) (hpM : pBV.toNat ≤ l0CardMaxP)
    (hsM : slotsBV.toNat ≤ l0CardMaxP) :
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
  unfold bwenMaxDim at hnM; unfold l0CardMaxP at hpM hsM
  have hStrEq : ((pBV + 7) &&& ~~~7).toNat = bwenAlign8 pBV.toNat :=
    bwenAlign8_bv_eq pBV (by omega)
  have hStrBnd : bwenAlign8 pBV.toNat ≤ 16392 := by unfold bwenAlign8; omega
  have hsp : slotsBV.toNat * pBV.toNat ≤ 16384 * 16384 := Nat.mul_le_mul hsM hpM
  have hS8 : (slotsBV * 8).toNat = slotsBV.toNat * 8 := by
    rw [BitVec.toNat_mul]; have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hSp8 : (slotsBV * pBV * 8).toNat = slotsBV.toNat * pBV.toNat * 8 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul]; have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hp8 : (pBV * 8).toNat = pBV.toNat * 8 := by
    rw [BitVec.toNat_mul]; have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hn8 : (nBV * 8).toNat = nBV.toNat * 8 := by
    rw [BitVec.toNat_mul]; have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have h2n8 : (2 * nBV * 8).toNat = 2 * nBV.toNat * 8 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul]
    have h2 : (2 : BitVec 64).toNat = 2 := rfl
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h2, h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64_bv : (64 : BitVec 64).toNat = 64 := rfl
  have h104_bv : (104#64 : BitVec 64).toNat = 104 := rfl
  have h192_bv : (192#64 : BitVec 64).toNat = 192 := rfl
  have step : ∀ {x y : BitVec 64} {a b : Nat},
      x.toNat = a → y.toNat = b → a + b < 2 ^ 32 → (x + y).toNat = a + b := by
    intro x y a b hx hy h; rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt (by omega)]
  have mk : ∀ {x : BitVec 64} {a : Nat}, x.toNat = a → a < 2 ^ 32 →
      workPtr + x = workPtr + BitVec.ofNat 64 a := by
    intro x a hx ha; congr 1; apply BitVec.eq_of_toNat_eq
    rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h104 : bwenAlign8 104 = 104 := rfl
  have h192 : bwenAlign8 192 = 192 := rfl
  have h64 : bwenOutHdrBytes = 64 := rfl
  rw [h64, h104, h192]
  have t1 := step h64_bv hS8 (by omega)
  have t2 := step t1 hSp8 (by omega)
  have t3 := step t2 h104_bv (by omega)
  have t4 := step t3 h192_bv (by omega)
  have t5 := step t4 h2n8 (by omega)
  have t6 := step t5 hp8 (by omega)
  have t7 := step t6 hn8 (by omega)
  have t8 := step t7 hn8 (by omega)
  have t9 := step t8 hp8 (by omega)
  have t10 := step t9 hp8 (by omega)
  have t11 := step t10 hStrEq (by omega)
  exact ⟨rfl, mk t1 (by omega), mk t2 (by omega), mk t3 (by omega), mk t4 (by omega),
    mk t5 (by omega), mk t6 (by omega), mk t7 (by omega), mk t8 (by omega),
    mk t9 (by omega), mk t10 (by omega), mk t11 (by omega)⟩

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
    have ha0 : a = 0 := by omega
    subst ha0
    rw [decodePool_beta (by omega), decodePool_pHi (by omega)]
    have hβ : (fun j : Fin P.p => f64ValRat (rowWs.getD (0 * P.p + j.val) 0#64)) =
        (fun j : Fin P.p => f64ValRat (rowWs.getD j.val 0#64)) := by
      funext j; simp
    rw [hβ]
    exact ⟨hopt.1, Nat.le_trans hopt.2.1 hqLe, hopt.2.2.1⟩
  · rw [decodePool_len] at ha hb; omega
  · rw [decodePool_len] at hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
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
  have hfPrev := hFinPrev (idx - 1) (by omega)
  have hOptPrev := hCertPrev (q - 1) (by omega) (by omega)
  have hPrevRowOpt :
      UnifiedL0CardOptAt P lam0 (q - 1) tol (f64ValRat pHiPrev)
        (fun j => f64ValRat (prevRow.getD j.val 0#64)) := by
    have h1 : q - 1 - 1 = idx - 1 := by omega
    have hβ : (fun j : Fin P.p => f64ValRat (prevRow.getD j.val 0#64)) =
        (fun j : Fin P.p => f64ValRat (pBetaC.getD ((q - 1 - 1) * P.p + j.val) 0#64)) := by
      funext j; rw [h1]; dsimp only [prevRow]; rw [row_take_getD j.isLt]
    rw [hβ]; simpa [pHiPrev, h1] using hOptPrev
  refine ⟨fun a ha => ?_, unifiedL0_topm_valid_singleton_of_optAt (by omega) hPrevRowOpt⟩
  have ha0 : a = 0 := by omega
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
  refine ⟨fun a ha => ?_, fun k hk1 hk2 => ?_⟩
  · by_cases haIdx : a = q - 1
    · subst haIdx
      have hf0 := hFin1 0 (by decide)
      refine ⟨by rw [hpHiGet]; simp; exact hf0.1, fun j => ?_⟩
      rw [hpBetaGet (q - 1) (by omega) j.val j.isLt]
      simp only [↓reduceIte]
      have hfj := hf0.2 j; simpa using hfj
    · have haPrev : a < q - 1 := by omega
      have hfPrev := hFinPrev a haPrev
      refine ⟨by rw [hpHiGet]; simp [haIdx]; exact hfPrev.1, fun j => ?_⟩
      rw [hpBetaGet a (by omega) j.val j.isLt]
      simp only [haIdx, ↓reduceIte]; exact hfPrev.2 j
  · by_cases hkQ : k = q
    · subst hkQ
      have hpE : pHiC'.getD (k - 1) 0#64 = pHiNew := by rw [hpHiGet]; simp
      have hβE : (fun j : Fin P.p => f64ValRat (pBetaC'.getD ((k - 1) * P.p + j.val) 0#64)) =
          (fun j : Fin P.p => f64ValRat (rowNew.getD j.val 0#64)) := by
        funext j; rw [hpBetaGet (k - 1) (by omega) j.val j.isLt]; simp
      dsimp only; rw [hpE, hβE]; exact hOptQ'
    · have hkPrev : k ≤ q - 1 := by omega
      have hne : k - 1 ≠ q - 1 := by omega
      have hpE : pHiC'.getD (k - 1) 0#64 = pHiC.getD (k - 1) 0#64 := by rw [hpHiGet]; simp [hne]
      have hβE : (fun j : Fin P.p => f64ValRat (pBetaC'.getD ((k - 1) * P.p + j.val) 0#64)) =
          (fun j : Fin P.p => f64ValRat (pBetaC.getD ((k - 1) * P.p + j.val) 0#64)) := by
        funext j; rw [hpBetaGet (k - 1) (by omega) j.val j.isLt]; simp [hne]
      dsimp only; rw [hpE, hβE]; exact hCertPrev k hk1 hkPrev

#assert_std3 l0_card_work_slab_split
#assert_std3 l0_card_slab_offs_eq
#assert_std3 pool_valid_of_insert_case
#assert_std3 path_step_preserve_certified

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
