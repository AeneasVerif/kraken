/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryWorkerReduce
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntrySingleCore
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.EntrySingle`: Single-Call 1-Pass Fused Checker WP Proof (`<= std3`)

Verifies `bwen_dual_shard_check_single_bytes` (`bwen_dual_shard.h`) axiom-clean and within the
default heartbeat budget, establishing `BwenDsSingleWitness` (`decodeProbWords pws = some P` +
`UnifiedCertWitness`) directly!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingle

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingleCore
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Arithmetic, List, and Framing Helpers -/

private theorem le_sub_of_add_le' {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.add_sub_cancel_left a b ▸ Nat.sub_le_sub_right h a

private theorem length_drop_take_of_le {α : Type} {l : List α} {d k : Nat}
    (h : d + k ≤ l.length) : ((l.drop d).take k).length = k := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (le_sub_of_add_le' h)]

private theorem ge_of_mul8_not_lt {w n k : Nat} (h8 : 8 * w = n) (hge : ¬ n < 8 * k) : k ≤ w :=
  Nat.le_of_mul_le_mul_left (h8.symm ▸ Nat.not_lt.mp hge) (by decide : 0 < 8)

private theorem exists_words64_of_mod8 {bs : List UInt8} (hmod : bs.length % 8 = 0)
    (hlt : bs.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64), 8 * ws.length = bs.length ∧ bytes64 ws = bs ∧
      8 * ws.length ≤ 2 ^ 64 := by
  have heq : bs.length = 8 * (bs.length / 8) := by
    have h := Nat.div_add_mod bs.length 8; rw [hmod, Nat.add_zero] at h; exact h.symm
  obtain ⟨ws, hL, hB⟩ := GrindCheckers.Common.exists_words64 (bs.length / 8) bs heq
  have h8 : 8 * ws.length = bs.length := by rw [hL, ← heq]
  exact ⟨ws, h8, hB, h8 ▸ Nat.le_of_lt (Nat.lt_trans hlt (by decide))⟩

private theorem dsOutMem_work_split4 (workPtr : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem (workPtr + 168#64) o =
      (array64 (workPtr + 168#64) [o.D_lo, o.P_hi, o.gap_hi, o.rad_hi] ⋆
       array64 (workPtr + 200#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n,
         o.partial_conj_hi, o.partial_reg_hi] ⋆
       array64 (workPtr + 256#64) [o.pS4, o.pA2_4, o.pCacheVlo, o.pCacheVhi, o.pCacheCn,
         o.pScreenOut, o.screenBase] ⋆
       array64 (workPtr + 312#64) [o.certified, o.screenedCount, o.errCode]) := by
  rw [dsOutMem_split4, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl

private theorem mul8_bwenAlign8_div8 (p : Nat) : 8 * (bwenAlign8 p / 8) = bwenAlign8 p :=
  Nat.mul_comm 8 _ ▸ bwenAlign8_div8_mul8 p

private theorem le_bwenAlign8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8; rw [Nat.mul_comm]
  have hm : (p + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 8))
  have h : 8 * ((p + 7) / 8) + (p + 7) % 8 ≤ 8 * ((p + 7) / 8) + 7 := Nat.add_le_add_left hm _
  rw [Nat.div_add_mod (p + 7) 8] at h
  exact Nat.le_of_add_le_add_right h

private theorem bwenAlign8_le (p : Nat) : bwenAlign8 p ≤ p + 7 := by
  unfold bwenAlign8; rw [Nat.mul_comm]
  have h : 8 * ((p + 7) / 8) ≤ 8 * ((p + 7) / 8) + (p + 7) % 8 := Nat.le_add_right _ _
  rwa [Nat.div_add_mod (p + 7) 8] at h

private theorem two_mul_add_self (k : Nat) : 2 * k + k = 3 * k := (Nat.succ_mul 2 k).symm

private theorem bwenAlign8_le_pow64 {p : Nat} (hp : p ≤ bwenMaxDim) : bwenAlign8 p ≤ 2 ^ 64 :=
  Nat.le_trans (bwenAlign8_le p) (Nat.le_trans (Nat.add_le_add_right hp 7) (by decide))

private theorem bv64_add_ofNat8_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 (8 * (x + y)) = a + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) := by
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem bv64_ofNat8_mul_const (c : Nat) (x : BitVec 64) :
    BitVec.ofNat 64 (8 * (c * x.toNat)) = BitVec.ofNat 64 c * x * 8#64 := by
  rw [Nat.mul_comm 8 (c * x.toNat), BitVec.ofNat_mul, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

private theorem bv64_add_p8 (a p : BitVec 64) :
    a + BitVec.ofNat 64 (8 * p.toNat) = a + p * 8#64 :=
  (addr_mul8 a p p.toNat rfl).symm

private theorem bv64_add_2p8 (a p : BitVec 64) :
    a + p * 8#64 + p * 8#64 = a + 2#64 * p * 8#64 := by
  rw [← bv64_add_p8, ← bv64_add_p8, ← bv64_add_ofNat8_add, ← Nat.two_mul, bv64_ofNat8_mul_const 2 p]

private theorem bv64_add_3p8 (a p : BitVec 64) :
    a + 2#64 * p * 8#64 + p * 8#64 = a + 3#64 * p * 8#64 := by
  rw [← bv64_add_p8, ← bv64_ofNat8_mul_const 2 p, ← bv64_add_ofNat8_add, two_mul_add_self,
    bv64_ofNat8_mul_const 3 p]

private theorem bv64_add_coff_scr (workPtr n p : BitVec 64) (s : Nat) :
    workPtr + (400#64 + 2#64 * n * 8#64) + 3#64 * p * 8#64 + BitVec.ofNat 64 (8 * s) =
      workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * n.toNat + (3 * p.toNat + s))) := by
  rw [bv64_add_ofNat8_add, bv64_add_ofNat8_add, bv64_ofNat8_mul_const 2 n,
    bv64_ofNat8_mul_const 3 p, ← BitVec.add_assoc workPtr 400#64]

private theorem list_split6_scr {α : Type} (xs : List α) (a b c : Nat) :
    let d1 := xs.drop a
    xs.take a ++ d1.take b ++ (d1.drop b).take b ++ (d1.drop (2 * b)).take b ++
      (d1.drop (3 * b)).take c ++ d1.drop (3 * b + c) = xs := by
  intro d1
  simp only [List.append_assoc]
  rw [← List.drop_drop (i := c) (j := 3 * b), List.take_append_drop,
    ← two_mul_add_self b, ← List.drop_drop (i := b) (j := 2 * b), List.take_append_drop,
    Nat.two_mul, ← List.drop_drop (i := b) (j := b), List.take_append_drop,
    List.take_append_drop, List.take_append_drop]

private theorem array64_append6_scr (workPtr n p : BitVec 64)
    {w2n vlo vhi cn scrW tailRem : List (BitVec 64)}
    (hw2 : w2n.length = 2 * n.toNat) (hv1 : vlo.length = p.toNat)
    (hv2 : vhi.length = p.toNat) (hcn : cn.length = p.toNat)
    (hscr : scrW.length = bwenAlign8 p.toNat / 8) :
    array64 (workPtr + 400#64) (w2n ++ vlo ++ vhi ++ cn ++ scrW ++ tailRem) =
      (array64 (workPtr + 400#64) w2n ⋆
       array64 (workPtr + (400#64 + 2#64 * n * 8#64)) vlo ⋆
       array64 (workPtr + (400#64 + 2#64 * n * 8#64) + p * 8#64) vhi ⋆
       array64 (workPtr + (400#64 + 2#64 * n * 8#64) + 2#64 * p * 8#64) cn ⋆
       array64 (workPtr + (400#64 + 2#64 * n * 8#64) + 3#64 * p * 8#64) scrW ⋆
       array64 (workPtr + 400#64 +
         BitVec.ofNat 64 (8 * (2 * n.toNat + (3 * p.toNat + bwenAlign8 p.toNat / 8))))
         tailRem) := by
  repeat rw [array64_append]
  conv =>
    lhs
    simp only [List.length_append, hw2, hv1, hv2, hcn, hscr, bv64_add_ofNat8_add,
      bv64_ofNat8_mul_const 2 n, BitVec.add_assoc workPtr 400#64 (2#64 * n * 8#64),
      bv64_add_p8, bv64_add_2p8, bv64_add_3p8]
  rw [bv64_add_coff_scr]

private theorem work_ds_rejoin_bytes {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdr s4' a2' tail' : List (BitVec 64)}
    {ps' : BwenProbStruct} {out' : BwenDsOutStruct} {R : Mem 64 → Prop} {m' : Mem 64}
    (hwwsL : 8 * wws.length = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hwwsGe50 : 50 ≤ wws.length)
    (hh : hdr.length = 8) (hs : s4'.length = 4) (ha : a2'.length = 4)
    (ht : tail'.length = wws.length - 50)
    (hm' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
      BwenDsOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
      array64 (workPtr + 400#64) tail' ⋆ R) m') :
    ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
  let wws' := hdr ++ ps'.toWords ++ out'.toWords ++ s4' ++ a2' ++ tail'
  have hlen' : wws'.length = wws.length := by
    simp only [wws', List.length_append, hh, hs, ha, ht, bwenProbStruct_toWords_length,
      bwenDsOutStruct_toWords_length]
    exact Nat.add_sub_of_le hwwsGe50
  refine ⟨bytes64 wws', by rw [bytes64_length_ds, hlen', hwwsL], ?_, ?_⟩
  · have hba : bytes64 wws' =
        bytes64 hdr ++ bytes64 (ps'.toWords ++ out'.toWords ++ s4' ++ a2' ++ tail') := by
      simp only [wws', List.append_assoc]; exact List.flatMap_append
    rw [hba, List.take_left' (by rw [bytes64_length_ds, hh])]
  · have h8' : 8 * wws'.length ≤ 2 ^ 64 :=
      hlen'.symm ▸ hwwsL.symm ▸ Nat.le_of_lt (Nat.lt_trans hwb60 (by decide))
    rw [← array64_eq_bytes workPtr wws' h8',
      ← work_ds_fixed_join workPtr hdr s4' a2' tail' ps' out' hh hs ha]
    exact fperm% hm'

private theorem work_ds_rejoin_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdr s4' a2' tail' : List (BitVec 64)}
    {ps' : BwenProbStruct} {out' : BwenDsOutStruct} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]}
    (hRet0 : ∀ (wb' : List UInt8) (m : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m → Q (0#64, ()) m)
    (hwwsL : 8 * wws.length = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hwwsGe50 : 50 ≤ wws.length)
    (hh : hdr.length = 8) (hs : s4'.length = 4) (ha : a2'.length = 4)
    (ht : tail'.length = wws.length - 50)
    (hm' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
      BwenDsOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
      array64 (workPtr + 400#64) tail' ⋆ R) m') : Q (0#64, ()) m' := by
  obtain ⟨wb', hlen', _, hm''⟩ := work_ds_rejoin_bytes hwwsL hwb60 hwwsGe50 hh hs ha ht hm'
  exact hRet0 wb' m' hlen' hm''

private theorem ds_single_tail_fits {n p wlenLen wwsLen tailLen : Nat} {doScr : Bool}
    (hwwsL : 8 * wwsLen = wlenLen) (htailL : tailLen = wwsLen - 50)
    (hwReq : 400 + 2 * n * 8 + (if doScr then 3 * p * 8 + bwenAlign8 p else 0) ≤ wlenLen) :
    2 * n ≤ tailLen ∧
    (doScr = true → 3 * p + bwenAlign8 p / 8 ≤ tailLen - 2 * n) := by
  have h50 : 8 * (50 + 2 * n) = 400 + 2 * n * 8 := by rw [Nat.mul_add, Nat.mul_comm 8 (2 * n)]
  have h1 : 50 + 2 * n ≤ wwsLen :=
    Nat.le_of_mul_le_mul_left
      (h50.symm ▸ hwwsL.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hwReq) (by decide : 0 < 8)
  refine ⟨htailL ▸ le_sub_of_add_le' h1, fun hds => ?_⟩
  rw [hds] at hwReq; simp only [↓reduceIte] at hwReq
  have h8 : 8 * (50 + 2 * n + (3 * p + bwenAlign8 p / 8)) =
      400 + 2 * n * 8 + (3 * p * 8 + bwenAlign8 p) := by
    rw [Nat.mul_add, h50, Nat.mul_add, Nat.mul_comm 8 (3 * p), mul8_bwenAlign8_div8]
  have h2 : 50 + 2 * n + (3 * p + bwenAlign8 p / 8) ≤ wwsLen :=
    Nat.le_of_mul_le_mul_left (h8.symm ▸ hwwsL.symm ▸ hwReq) (by decide : 0 < 8)
  rw [htailL, Nat.sub_sub]; exact le_sub_of_add_le' h2

private theorem flags_eq_1_or_3 {f : BitVec 64}
    (h1 : (f &&& 1#64) ≠ 0#64) (h2 : (f &&& ~~~(3#64)) = 0#64) :
    f = 1#64 ∨ f = 3#64 := by
  have hxEq : f = (f &&& 3#64) := by
    apply BitVec.eq_of_getElem_eq; intro i h64
    have hi := congrArg (fun v : BitVec 64 => v[i]) h2
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi ⊢
    cases h3 : (3#64)[i]
    · rw [h3, Bool.not_false, Bool.and_true] at hi; rw [hi, Bool.and_false]
    · rw [Bool.and_true]
  have hle3 : f.toNat ≤ 3 := by
    rw [hxEq, BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  match hfn : f.toNat with
  | 0 => exact absurd (by rw [show f = 0#64 from BitVec.eq_of_toNat_eq hfn]; rfl) h1
  | 1 => exact Or.inl (BitVec.eq_of_toNat_eq hfn)
  | 2 => exact absurd (by rw [show f = 2#64 from BitVec.eq_of_toNat_eq hfn]; rfl) h1
  | 3 => exact Or.inr (BitVec.eq_of_toNat_eq hfn)
  | k + 4 =>
    rw [hfn] at hle3
    exact absurd hle3
      (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_left 4 k)))

private theorem bv64_mul_c8_toNat (c : Nat) (x : BitVec 64)
    (hc : c ≤ 3) (hx : x.toNat ≤ bwenMaxDim) :
    (BitVec.ofNat 64 c * x * 8#64).toNat = c * x.toNat * 8 := by
  have h1 : c * x.toNat ≤ 3 * bwenMaxDim := Nat.mul_le_mul hc hx
  have hcx : (BitVec.ofNat 64 c * x).toNat = c * x.toNat := by
    rw [BitVec.toNat_mul, toNat_ofNat_lt64 (Nat.lt_of_le_of_lt hc (by decide : 3 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 (by decide : 3 * bwenMaxDim < 2 ^ 64))]
  rw [BitVec.toNat_mul, hcx, show (8#64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 h1)
      (by decide : 3 * bwenMaxDim * 8 < 2 ^ 64))]

private theorem cws_len_of_clen_eq {clen p n : BitVec 64} {cb : List UInt8}
    {cws : List (BitVec 64)}
    (hclen : clen.toNat = cb.length) (hcwsL : 8 * cws.length = cb.length)
    (hpM : p.toNat ≤ bwenMaxDim) (hnM : n.toNat ≤ bwenMaxDim)
    (hEq : clen = 16#64 + (p + n) * 8#64) :
    cws.length = 2 + p.toNat + n.toNat := by
  have hpnLe : p.toNat + n.toNat ≤ 2 * bwenMaxDim := by
    rw [Nat.two_mul]; exact Nat.add_le_add hpM hnM
  have hpn : (p + n).toNat = p.toNat + n.toNat :=
    bv64_add_toNat p n (Nat.lt_of_le_of_lt hpnLe (by decide : 2 * bwenMaxDim < 2 ^ 64))
  have hmul : ((p + n) * 8#64).toNat = (p.toNat + n.toNat) * 8 := by
    rw [BitVec.toNat_mul, hpn, show (8#64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hpnLe)
        (by decide : 2 * bwenMaxDim * 8 < 2 ^ 64))]
  have hadd : (16#64 + (p + n) * 8#64).toNat = 16 + (p.toNat + n.toNat) * 8 :=
    hmul ▸ bv64_add_toNat 16#64 ((p + n) * 8#64) (hmul ▸ Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpnLe) 16)
      (by decide : 16 + 2 * bwenMaxDim * 8 < 2 ^ 64))
  have h8 : 8 * cws.length = 8 * (2 + p.toNat + n.toNat) := by
    rw [hcwsL, ← hclen, hEq, hadd, Nat.add_assoc 2, Nat.mul_add, Nat.mul_comm 8 (p.toNat + n.toNat)]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h8

private theorem ds_reqSz_toNat {n p : BitVec 64} (doScr : Bool)
    (hnM : n.toNat ≤ bwenMaxDim) (hpM : p.toNat ≤ bwenMaxDim) :
    (if doScr then 400#64 + 2#64 * n * 8#64 + 3#64 * p * 8#64 + ((p + 7#64) &&& ~~~7#64)
      else 400#64 + 2#64 * n * 8#64).toNat =
      400 + 2 * n.toNat * 8 +
        (if doScr then 3 * p.toNat * 8 + bwenAlign8 p.toNat else 0) := by
  have h2n8 : (2#64 * n * 8#64).toNat = 2 * n.toNat * 8 := bv64_mul_c8_toNat 2 n (by decide) hnM
  have hbaseLe : 400 + 2 * n.toNat * 8 ≤ 400 + 2 * bwenMaxDim * 8 :=
    Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hnM)) 400
  have hbase : (400#64 + 2#64 * n * 8#64).toNat = 400 + 2 * n.toNat * 8 :=
    h2n8 ▸ bv64_add_toNat 400#64 (2#64 * n * 8#64)
      (h2n8 ▸ Nat.lt_of_le_of_lt hbaseLe (by decide : 400 + 2 * bwenMaxDim * 8 < 2 ^ 64))
  cases doScr
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hbase
  · have h3p8 : (3#64 * p * 8#64).toNat = 3 * p.toNat * 8 := bv64_mul_c8_toNat 3 p (by decide) hpM
    have h3p8Le : 3 * p.toNat * 8 ≤ 3 * bwenMaxDim * 8 :=
      Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 3 hpM)
    have halLe : bwenAlign8 p.toNat ≤ bwenMaxDim + 7 :=
      Nat.le_trans (bwenAlign8_le p.toNat) (Nat.add_le_add_right hpM 7)
    have hal : ((p + 7#64) &&& ~~~7#64).toNat = bwenAlign8 p.toNat :=
      bwenAlign8_bv_eq p (Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 7)
        (by decide : bwenMaxDim + 7 < 2 ^ 64))
    have hs1Le := Nat.add_le_add hbaseLe h3p8Le
    have hs1 : (400#64 + 2#64 * n * 8#64 + 3#64 * p * 8#64).toNat =
        400 + 2 * n.toNat * 8 + 3 * p.toNat * 8 :=
      hbase ▸ h3p8 ▸ bv64_add_toNat (400#64 + 2#64 * n * 8#64) (3#64 * p * 8#64)
        (hbase ▸ h3p8 ▸ Nat.lt_of_le_of_lt hs1Le
          (by decide : 400 + 2 * bwenMaxDim * 8 + 3 * bwenMaxDim * 8 < 2 ^ 64))
    have hs2 : (400#64 + 2#64 * n * 8#64 + 3#64 * p * 8#64 + ((p + 7#64) &&& ~~~7#64)).toNat =
        400 + 2 * n.toNat * 8 + 3 * p.toNat * 8 + bwenAlign8 p.toNat :=
      hs1 ▸ hal ▸ bv64_add_toNat _ _ (hs1 ▸ hal ▸ Nat.lt_of_le_of_lt (Nat.add_le_add hs1Le halLe)
        (by decide : 400 + 2 * bwenMaxDim * 8 + 3 * bwenMaxDim * 8 + (bwenMaxDim + 7) < 2 ^ 64))
    simp only [↓reduceIte, hs2, Nat.add_assoc]


/-! ## 2. Entry Slices & `bwen_dual_shard_check_single_bytes_wp` -/

private c0_subexpr_slice! dsSinglePreHdrSlice from bwen_dual_shard_check_single_bytes_body
  at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! dsSinglePostHdrSlice from bwen_dual_shard_check_single_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_jnz 5, jnzF]]

private c0_subexpr_slice! dsSingleOutInitSlice from bwen_dual_shard_check_single_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF] cut [k at [to_group 1]]

private c0_subexpr_slice! dsSinglePostParseSlice from bwen_dual_shard_check_single_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1]
  cut [k at [entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT]]

private c0_subexpr_slice! dsSinglePostMetaSlice from bwen_dual_shard_check_single_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1, entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT]
  cut [k at [to_group 1, body 0, to_group 1, body 0,
             to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
             to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF, to_group 1]]

private c0_subexpr_slice! dsSingleSetupScrSlice from bwen_dual_shard_check_single_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF, to_group 1, entry, to_call 1, to_jnz 1, jnzT, to_call 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF, to_group 1]
  cut [k at [body 0]]

private theorem dsSingleSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_dual_shard_check_single_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      dsSinglePreHdrSlice p4 p5
        (dsSinglePostHdrSlice p0 p2 p3 p5 (fun fixedSz =>
          dsSingleOutInitSlice p4 (fun probOut outOut =>
            dsSinglePostParseSlice p0 p1 p4 probOut
              (dsSinglePostMetaSlice p2 p3 p4 p5 fixedSz probOut
                (fun n p tol doScr work2n =>
                  dsSingleSetupScrSlice p4 fixedSz outOut n p doScr
                    (fun scrBuf =>
                      dsSingleCoreSub p2 p4 probOut outOut p tol doScr work2n scrBuf)))))) := rfl

private theorem ds_single_out_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {out0 : BwenDsOutStruct} {Rpre : Mem 64 → Prop} {m8 : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (BwenDsOutMem (workPtr + 168#64) out0 ⋆ Rpre) m8)
    (hK : ∀ m2 : Mem 64,
      (BwenDsOutMem (workPtr + 168#64) { out0 with
        pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
        pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
        pScreenOut := 0#64, screenBase := 0#64,
        D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
        certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk } ⋆ Rpre) m2 →
      wp Γ Q X (k (workPtr + 64#64) (workPtr + 168#64)) m2) :
    wp Γ Q X (dsSingleOutInitSlice workPtr k) m8 := by
  unfold dsSingleOutInitSlice
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits, rad_hi := ivPInfBits,
    certified := 0#64, screenedCount := 0#64, errCode := bwenErrOk }
  rw [dsOutMem_work_split4] at hm
  ffocus [array64 (workPtr + 168#64) _, array64 (workPtr + 256#64) _,
    array64 (workPtr + 312#64) _] at hm as (Rf, hRf)
  have hLift : ∀ m2 : Mem 64,
      (array64 (workPtr + 168#64) [ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits] ⋆
       array64 (workPtr + 256#64) [workPtr + 336#64, workPtr + 368#64, 0#64, 0#64, 0#64, 0#64,
         0#64] ⋆
       array64 (workPtr + 312#64) [0#64, 0#64, bwenErrOk] ⋆ Rf) m2 →
      (BwenDsOutMem (workPtr + 168#64) outInit ⋆ Rpre) m2 := fun m2 hmPost => by
    rw [hRf] at hmPost; rw [dsOutMem_work_split4]; dsimp only [outInit]; exact fperm% hmPost
  sym =>
    fsteps_nogrp
    tactic =>
      refine hK _ (hLift _ ?_)
      dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]; framecalc

private theorem ds_single_pre_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64} {k : Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hwlen : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ (wws : List (BitVec 64)) (m8 : Mem 64),
      8 * wws.length = wb.length → 8 * wws.length ≤ 2 ^ 64 → 8 ≤ wws.length →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
        0#64] ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m8 →
      wp Γ Q X k m8) :
    wp Γ Q X (dsSinglePreHdrSlice workPtr wlen k) mem := by
  unfold dsSinglePreHdrSlice
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hRet0 wb mem rfl hm
    ftactic =>
      have hw64 : ¬ wlen.toNat < 64 := by assumption
      have hwal : ((workPtr ||| wlen) &&& 7#64) = 0#64 := by assumption
      have hwMod8 : wb.length % 8 = 0 := by
        rw [← hwlen]; exact mod8_of_or_and7_ds workPtr wlen hwal
      obtain ⟨wws, hwwsL, hwwsB, h8wws⟩ := exists_words64_of_mod8 hwMod8 hwb60
      have hwwsGe8 : 8 ≤ wws.length := ge_of_mul8_not_lt hwwsL (hwlen ▸ hw64)
      have hmW8 : (array64 workPtr [wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64,
          wws.getD 3 0#64, wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64] ⋆
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R))
            mem := by
        have htk8 : wws.take 8 = [wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64,
            wws.getD 3 0#64, wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64,
            wws.getD 7 0#64] := by
          match wws, hwwsGe8 with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
        rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws, array64_split_at workPtr wws 8 hwwsGe8,
          htk8] at hm
        exact fperm% hm
      clear hm
      sym =>
        fsteps
        tactic =>
          refine hK wws _ hwwsL h8wws hwwsGe8 ?_
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc

private theorem ds_single_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hclen : clen.toNat = cb.length) (hwlen : wlen.toNat = wb.length)
    (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hK : ∀ (cws wws : List (BitVec 64)) (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct)
        (s4_0 a2_0 tailW : List (BitVec 64)) (m8 : Mem 64),
        8 * wws.length = wb.length → 50 ≤ wws.length →
        8 * cws.length = cb.length → bytes64 cws = cb → 8 * cws.length ≤ 2 ^ 64 → 2 ≤ cws.length →
        s4_0.length = 4 → a2_0.length = 4 → tailW.length = wws.length - 50 →
        (BwenDsOutMem (workPtr + 168#64) out0 ⋆
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆
           array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
             0#64] ⋆
           BwenProbMem (workPtr + 64#64) ps0 ⋆
           array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
           array64 (workPtr + 400#64) tailW ⋆ R)) m8 →
        wp Γ Q X (k 400#64) m8) :
    wp Γ Q X (dsSinglePreHdrSlice workPtr wlen
      (dsSinglePostHdrSlice probPtr certPtr clen wlen k)) mem := by
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  refine ds_single_pre_hdr_wp hm hwlen hwb60 hRet0 fun wws m8 hwwsL h8wws hwwsGe8 hm8 => ?_
  let wws1 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ++ wws.drop 8
  have hwws1L : wws1.length = wws.length := by
    rw [List.length_append, List.length_drop]; exact Nat.add_sub_of_le hwwsGe8
  have hFailPre : Q (0#64, ()) m8 := by
    refine hRet0 (bytes64 wws1) m8 (by rw [bytes64_length_ds, hwws1L, hwwsL]) ?_
    rw [← array64_eq_bytes workPtr wws1 (hwws1L.symm ▸ h8wws),
      array64_append workPtr _ (wws.drop 8)]
    exact fperm% hm8
  unfold dsSinglePostHdrSlice
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hFailPre
    ftactic =>
      have hbMin : ¬ clen.toNat < 16 := by assumption
      have hbal : ((certPtr ||| clen) &&& 7#64) = 0#64 := by assumption
      have hw400 : ¬ wlen.toNat < 400 := by assumption
      have hbMod8 : cb.length % 8 = 0 := by
        rw [← hclen]; exact mod8_of_or_and7_ds certPtr clen hbal
      obtain ⟨cws, hcwsL, hcwsB, h8cws⟩ := exists_words64_of_mod8 hbMod8 hcb60
      have hcwsGe2 : 2 ≤ cws.length := ge_of_mul8_not_lt hcwsL (hclen ▸ hbMin)
      have hwwsGe50 : 50 ≤ wws.length := ge_of_mul8_not_lt hwwsL (hwlen ▸ hw400)
      have hwws1Ge50 : 50 ≤ wws1.length := hwws1L.symm ▸ hwwsGe50
      have hmArr : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr wws1 ⋆ R) m8 := by
        rw [array64_append workPtr _ (wws.drop 8)]; exact fperm% hm8
      rw [work_ds_fixed_split workPtr wws1 hwws1Ge50] at hmArr
      have htk8 : wws1.take 8 =
          [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] := rfl
      rw [htk8] at hmArr
      exact hK cws wws (bwenProbOfListDs ((wws1.drop 8).take 13))
        (bwenDsOutOfList ((wws1.drop 21).take 21))
        ((wws1.drop 42).take 4) ((wws1.drop 46).take 4) (wws1.drop 50) m8 hwwsL hwwsGe50
        hcwsL hcwsB h8cws hcwsGe2
        (length_drop_take_of_le (Nat.le_trans (by decide : 42 + 4 ≤ 50) hwws1Ge50))
        (length_drop_take_of_le hwws1Ge50) (by rw [List.length_drop, hwws1L]) (fperm% hmArr)

private theorem ds_single_setup_scr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3b : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hwlen : wlen.toNat = wb.length) (hwwsL : 8 * wws.length = wb.length)
    (hcwsB : bytes64 cws = cb) (h8cws : 8 * cws.length ≤ 2 ^ 64)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true) (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hflags13 : cws.getD 1 0#64 = 1#64 ∨ cws.getD 1 0#64 = 3#64)
    (hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat)
    (hwReq : 400 + 2 * ps1.n.toNat * 8 +
        (if ((cws.getD 1 0#64) &&& 2#64) != 0#64 then 3 * ps1.p.toNat * 8 +
          bwenAlign8 ps1.p.toNat else 0) ≤ wlen.toNat)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm3bFull : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆
        BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b)
    (hpS4_0 : outInit.pS4 = workPtr + 336#64) (hpA2_0 : outInit.pA2_4 = workPtr + 368#64)
    (hpCV1_0 : outInit.pCacheVlo = 0#64) (hpScr_0 : outInit.pScreenOut = 0#64) :
    wp Γ Q X (dsSingleSetupScrSlice workPtr 400#64 (workPtr + 168#64) ps1.n ps1.p
      (((cws.getD 1 0#64) &&& 2#64) != 0#64)
      (fun scrBuf => dsSingleCoreSub certPtr workPtr (workPtr + 64#64) (workPtr + 168#64)
        ps1.p (cws.getD 0 0#64) (((cws.getD 1 0#64) &&& 2#64) != 0#64) (workPtr + 400#64)
        scrBuf)) m3b := by
  unfold dsSingleSetupScrSlice
  have hpM := hMeta.2.2.2.1
  let hdrNP : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
  let tolBits := cws.getD 0 0#64
  let flags := cws.getD 1 0#64
  let certHdr := [tolBits, flags]
  let betaWs := (cws.drop 2).take ps1.p.toNat
  let thetaWs := (cws.drop (2 + ps1.p.toNat)).take ps1.n.toNat
  have hcwsGe2 : 2 ≤ cws.length :=
    hcwsEq ▸ Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_add_right _ _)
  have hbetaL : betaWs.length = ps1.p.toNat :=
    length_drop_take_of_le (hcwsEq ▸ Nat.le_add_right _ _)
  have hthetaL : thetaWs.length = ps1.n.toNat :=
    length_drop_take_of_le (Nat.le_of_eq hcwsEq.symm)
  have hCertSplit : array64 certPtr cws =
      (array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
       array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs) := by
    have hdrop2 : ps1.p.toNat ≤ (cws.drop 2).length := by
      rw [List.length_drop, hcwsEq, Nat.add_assoc, Nat.add_sub_cancel_left]
      exact Nat.le_add_right _ _
    rw [array64_split_at certPtr cws 2 hcwsGe2, array64_split_at _ (cws.drop 2) ps1.p.toNat hdrop2]
    have htk2 : cws.take 2 = certHdr := by
      dsimp only [certHdr, tolBits, flags]
      match cws, hcwsGe2 with | _ :: _ :: _, _ => rfl
    have hthEq : (cws.drop 2).drop ps1.p.toNat = thetaWs := by
      rw [List.drop_drop]; dsimp only [thetaWs]
      rw [List.take_of_length_le
        (by rw [List.length_drop, hcwsEq, Nat.add_sub_cancel_left]; exact Nat.le_refl _)]
    have haddr : certPtr + BitVec.ofNat 64 (8 * 2) + BitVec.ofNat 64 (8 * ps1.p.toNat) =
        certPtr + 16#64 + ps1.p * 8#64 := (addr_mul8 (certPtr + 16#64) ps1.p ps1.p.toNat rfl).symm
    rw [htk2, hthEq, show certPtr + BitVec.ofNat 64 (8 * 2) = certPtr + 16#64 from rfl, haddr]
    sep_perm!
  let doScr : Bool := (flags &&& 2#64) != 0#64
  let scrWords := if doScr then bwenAlign8 ps1.p.toNat / 8 else 0
  let coff : BitVec 64 := 400#64 + 2#64 * ps1.n * 8#64
  let outA : BwenDsOutStruct :=
    if doScr then { outInit with
      pCacheVlo := workPtr + coff,
      pCacheVhi := workPtr + coff + ps1.p * 8#64,
      pCacheCn := workPtr + coff + 2#64 * ps1.p * 8#64 }
    else outInit
  have ⟨hw2nFit, hfitScrRaw⟩ :=
    ds_single_tail_fits (doScr := doScr) (hwlen ▸ hwwsL) htailL hwReq
  let w2nWs := tailW.take (2 * ps1.n.toNat)
  let after2n := tailW.drop (2 * ps1.n.toNat)
  have hw2nL : w2nWs.length = 2 * ps1.n.toNat := List.length_take_of_le hw2nFit
  let cacheVlo0 := if doScr then after2n.take ps1.p.toNat else []
  let cacheVhi0 := if doScr then (after2n.drop ps1.p.toNat).take ps1.p.toNat else []
  let cacheCn0 := if doScr then (after2n.drop (2 * ps1.p.toNat)).take ps1.p.toNat else []
  let scrBs0 : List (BitVec 8) :=
    if doScr then (bytes64 ((after2n.drop (3 * ps1.p.toNat)).take scrWords)).map UInt8.toBitVec
    else []
  let tailRem := if doScr then after2n.drop (3 * ps1.p.toNat + scrWords) else after2n
  have hfitScrAll : doScr = true →
      3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 ≤ after2n.length := fun hds => by
    rw [List.length_drop]; exact hfitScrRaw hds
  have hvloL : doScr = true → cacheVlo0.length = ps1.p.toNat := fun h => by
    have hfit := Nat.le_trans (Nat.le_add_right _ _) (hfitScrAll h)
    simp only [cacheVlo0, h, ↓reduceIte]
    exact List.length_take_of_le (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) hfit)
  have hvhiL : doScr = true → cacheVhi0.length = ps1.p.toNat := fun h => by
    have hfit := Nat.le_trans (Nat.le_add_right _ _) (hfitScrAll h)
    simp only [cacheVhi0, h, ↓reduceIte]
    exact length_drop_take_of_le (Nat.le_trans
      (Nat.two_mul ps1.p.toNat ▸ Nat.mul_le_mul_right ps1.p.toNat (by decide : 2 ≤ 3)) hfit)
  have hcnL : doScr = true → cacheCn0.length = ps1.p.toNat := fun h => by
    have hfit := Nat.le_trans (Nat.le_add_right _ _) (hfitScrAll h)
    simp only [cacheCn0, h, ↓reduceIte]
    exact length_drop_take_of_le (Nat.succ_mul 2 ps1.p.toNat ▸ hfit)
  have hscrBsL : doScr = true → scrBs0.length = bwenAlign8 ps1.p.toNat := fun hds => by
    have hfit := hfitScrAll hds
    simp only [scrBs0, scrWords, hds, ↓reduceIte, List.length_map, bytes64_length_ds,
      length_drop_take_of_le hfit, mul8_bwenAlign8_div8]
  have hRejoin : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
      (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
        cn'.length = ps1.p.toNat) →
      w2n'.length = 2 * ps1.n.toNat → scr'.length = scrBs0.length →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
        array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) w2n' ⋆
        (if doScr then
          array64 (workPtr + coff) vlo' ⋆
          array64 (workPtr + coff + ps1.p * 8#64) vhi' ⋆
          array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cn' ⋆
          array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scr'
         else emp) ⋆
        array64 (workPtr + 400#64 +
          BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
            (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
        Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' vlo' vhi' cn' w2n' scr' m' hh hs4' ha2' hC' hw2' hsc' hm'
    rcases hflags13 with hfl1 | hfl3
    · have hdsF : doScr = false := by dsimp only [doScr, flags]; rw [hfl1]; rfl
      simp only [hdsF, Bool.false_eq_true, ↓reduceIte, sep_emp, Nat.add_zero] at hm'
      have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) (w2n' ++ tailRem) ⋆ Rtail) m' := by
        rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws, hCertSplit,
            array64_append (workPtr + 400#64) w2n' tailRem, hw2']
        exact fperm% hm'
      have htailF : (w2n' ++ tailRem).length = wws.length - 50 := by
        simp only [List.length_append, hw2', tailRem, hdsF, Bool.false_eq_true, ↓reduceIte,
          after2n, List.length_drop]
        rw [Nat.add_sub_of_le hw2nFit, htailL]
      exact hBackAll hdr out' s4' a2' (w2n' ++ tailRem) m' hh hs4' ha2' htailF h1
    · have hdsT : doScr = true := by dsimp only [doScr, flags]; rw [hfl3]; rfl
      have hfitT := hfitScrAll hdsT
      obtain ⟨hv1', hv2', hcn'⟩ := hC' hdsT
      simp only [hdsT, ↓reduceIte] at hm'
      have hscW : scrWords = bwenAlign8 ps1.p.toNat / 8 := by simp [scrWords, hdsT]
      obtain ⟨scrW', hscrW'L, hscrW'B⟩ :=
        GrindCheckers.Common.exists_words64 (bwenAlign8 ps1.p.toNat / 8) (bytesOf (t := i8) scr')
          (by rw [EntryWorkerReduce.bytesOf_i8_length, hsc', hscrBsL hdsT, mul8_bwenAlign8_div8])
      let tail' := w2n' ++ vlo' ++ vhi' ++ cn' ++ scrW' ++ tailRem
      have htail'L : tail'.length = wws.length - 50 := by
        simp only [tail', List.length_append, hw2', hv1', hv2', hcn', hscrW'L, tailRem, hdsT,
          ↓reduceIte, hscW, List.length_drop]
        rw [Nat.add_assoc (2 * ps1.n.toNat), Nat.add_assoc (2 * ps1.n.toNat),
          Nat.add_assoc (2 * ps1.n.toNat), Nat.add_assoc (2 * ps1.n.toNat),
          ← Nat.two_mul, two_mul_add_self, Nat.add_sub_of_le hfitT,
          List.length_drop, Nat.add_sub_of_le hw2nFit, htailL]
      have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
        have hscLen : scr'.length ≤ 2 ^ 64 := hsc' ▸ hscrBsL hdsT ▸ bwenAlign8_le_pow64 hpM
        have h8scrW : 8 * scrW'.length ≤ 2 ^ 64 := by
          rw [hscrW'L, mul8_bwenAlign8_div8]; exact bwenAlign8_le_pow64 hpM
        rw [array_i8_eq_bytes _ scr' hscLen, ← hscrW'B,
            ← array64_eq_bytes _ scrW' h8scrW] at hm'
        rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws, hCertSplit]
        dsimp only [tail']
        rw [array64_append6_scr workPtr ps1.n ps1.p hw2' hv1' hv2' hcn' hscrW'L]
        dsimp only [coff] at hm'; exact fperm% hm'
      exact hBackAll hdr out' s4' a2' tail' m' hh hs4' ha2' htail'L h1
  let Post4 (m4 : Mem 64) : Prop :=
    (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
      array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
      array64 workPtr hdrNP ⋆ BwenDsOutMem (workPtr + 168#64) outA ⋆
      array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
      array64 (workPtr + 400#64) w2nWs ⋆
      (if doScr then
        array64 (workPtr + coff) cacheVlo0 ⋆
        array64 (workPtr + coff + ps1.p * 8#64) cacheVhi0 ⋆
        array64 (workPtr + coff + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
        array (t := i8) (workPtr + coff + 3#64 * ps1.p * 8#64) scrBs0
       else emp) ⋆
      array64 (workPtr + 400#64 +
        BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
          (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
      Rtail) m4
  refine wp_join_group (ts := [i64])
    (fun (scrBuf, ()) m4 =>
      (doScr = true → scrBuf = workPtr + coff + 3#64 * ps1.p * 8#64) ∧ Post4 m4)
    (fun _ (scrBuf, ()) m4 ⟨hscrBufEq, hm4A⟩ => ?_)
    (fun _ _ => ?_)
  · exact ds_single_core_wp (X := X) (doScr := doScr) (outA := outA)
      (cacheVlo0 := cacheVlo0) (cacheVhi0 := cacheVhi0) (cacheCn0 := cacheCn0) (scrBs0 := scrBs0)
      hAddHi hSubLo hSetup hBwenSlice hGrpEval
      hDualFit hPrimalFit hFinalize hScreen hpwsB hcwsB hLay hMeta
      rfl rfl rfl htolF htolNN hflags13 hcwsEq rfl hbetaL hthetaL hw2nL hs4L0 ha2L0
      hvloL hvhiL hcnL (fun h => hscrBsL h ▸ le_bwenAlign8 ps1.p.toNat) hscrBufEq
      (by dsimp only [outA]; split <;> exact hpS4_0)
      (by dsimp only [outA]; split <;> exact hpA2_0)
      (by dsimp only [outA]; split <;> exact hpScr_0)
      ⟨fun h => by simp [outA, h, coff], fun h => by simp [outA, h, hpCV1_0]⟩
      hRet0 hRejoin hQ hm4A
  · rcases hflags13 with hfl1 | hfl3
    · have hdsF : doScr = false := by dsimp only [doScr, flags]; rw [hfl1]; rfl
      rw [hfl1]; sym => fsteps_nogrp; tactic =>
        refine ⟨fun h => by simp [hdsF] at h, ?_⟩
        simp only [Post4, hdsF, Bool.false_eq_true, ↓reduceIte, outA, tailRem, sep_emp,
          Nat.add_zero]
        have h1 := hm3bFull
        rw [hCertSplit, array64_split_at (workPtr + 400#64) tailW (2 * ps1.n.toNat) hw2nFit] at h1
        dsimp only [w2nWs, after2n, hdrNP]; exact fperm% h1
    · have hdsT : doScr = true := by dsimp only [doScr, flags]; rw [hfl3]; rfl
      rw [dsOutMem_work_split4] at hm3bFull
      ffocus [array64 (workPtr + 256#64) _] at hm3bFull as (Rscr, hRscr)
      have hLiftScr : ∀ m' : Mem 64,
          (array64 (workPtr + 256#64) [outInit.pS4, outInit.pA2_4,
            workPtr + coff, workPtr + coff + ps1.p * 8#64, workPtr + coff + 2#64 * ps1.p * 8#64,
            outInit.pScreenOut, outInit.screenBase] ⋆ Rscr) m' → Post4 m' := fun m' hPost => by
        rw [hRscr] at hPost
        have hBackOut : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
            array64 workPtr hdrNP ⋆ BwenDsOutMem (workPtr + 168#64) outA ⋆
            array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
            array64 (workPtr + 400#64) tailW ⋆ Rtail) m' := by
          rw [dsOutMem_work_split4]; simp only [outA, hdsT, ↓reduceIte, hdrNP]; exact fperm% hPost
        have hscrW'L : ((after2n.drop (3 * ps1.p.toNat)).take
            (bwenAlign8 ps1.p.toNat / 8)).length = bwenAlign8 ps1.p.toNat / 8 :=
          length_drop_take_of_le (hfitScrAll hdsT)
        have hsp6 := list_split6_scr tailW (2 * ps1.n.toNat) ps1.p.toNat
          (bwenAlign8 ps1.p.toNat / 8)
        have h8take : 8 * ((after2n.drop (3 * ps1.p.toNat)).take
            (bwenAlign8 ps1.p.toNat / 8)).length ≤ 2 ^ 64 := by
          rw [hscrW'L, mul8_bwenAlign8_div8]; exact bwenAlign8_le_pow64 hpM
        have hv1T := hvloL hdsT; simp only [cacheVlo0, hdsT, ↓reduceIte] at hv1T
        have hv2T := hvhiL hdsT; simp only [cacheVhi0, hdsT, ↓reduceIte] at hv2T
        have hcnT := hcnL hdsT; simp only [cacheCn0, hdsT, ↓reduceIte] at hcnT
        rw [hCertSplit, ← hsp6,
          array64_append6_scr workPtr ps1.n ps1.p hw2nL hv1T hv2T hcnT hscrW'L] at hBackOut
        rw [array64_eq_bytes (workPtr + coff + 3#64 * ps1.p * 8#64) _ h8take,
          bytes_eq_array_i8 (workPtr + coff + 3#64 * ps1.p * 8#64) _
            (by rw [bytes64_length_ds]; exact h8take)] at hBackOut
        simp only [Post4, hdsT, ↓reduceIte, cacheVlo0, cacheVhi0, cacheCn0, scrBs0, tailRem,
          scrWords, w2nWs, coff]
        exact fperm% hBackOut
      rw [hfl3]; sym => fsteps_nogrp; tactic =>
        refine ⟨fun _ => by
          dsimp only [coff]; rw [← BitVec.add_assoc, BitVec.add_assoc workPtr]; rfl, hLiftScr _ ?_⟩
        dsimp only [coff]; framecalc

private theorem ds_single_post_meta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {cws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val .bool → Val i64 → Expr Val Cont [i64]}
    (hclen : clen.toNat = cb.length) (hcwsL : 8 * cws.length = cb.length)
    (hcwsB : bytes64 cws = cb) (h8cws : 8 * cws.length ≤ 2 ^ 64) (hcwsGe2 : 2 ≤ cws.length)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (bytes certPtr cb ⋆
         array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
           0#64] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3)
    (hK : ∀ m3b : Mem 64,
        f64IsFinite (cws.getD 0 0#64) = true → 0 ≤ f64ValRat (cws.getD 0 0#64) →
        (cws.getD 1 0#64 = 1#64 ∨ cws.getD 1 0#64 = 3#64) →
        cws.length = 2 + ps1.p.toNat + ps1.n.toNat →
        400 + 2 * ps1.n.toNat * 8 +
          (if ((cws.getD 1 0#64) &&& 2#64) != 0#64 then 3 * ps1.p.toNat * 8 +
            bwenAlign8 ps1.p.toNat else 0) ≤ wlen.toNat →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
            ps1.p] ⋆
          BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b →
        wp Γ Q X (k ps1.n ps1.p (cws.getD 0 0#64) (((cws.getD 1 0#64) &&& 2#64) != 0#64)
          (workPtr + 400#64)) m3b) :
    wp Γ Q X (dsSinglePostMetaSlice certPtr clen workPtr wlen 400#64 (workPtr + 64#64) k) m3 := by
  unfold dsSinglePostMetaSlice
  have hnM := hMeta.2.1; have hpM := hMeta.2.2.2.1
  let hdrNP : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
  have hRet0Cert : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      Q (0#64, ()) m' := fun hdr out' s4' a2' tail' m' hh hs ha ht hm' => by
    have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
      rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws]; exact hm'
    obtain ⟨wb', hl', _, hm''⟩ := hBackAll hdr out' s4' a2' tail' m' hh hs ha ht h1
    exact hRet0 wb' m' hl' hm''
  rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws] at hm3Prob
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm3Prob
  ffocus [array64 (workPtr + 64#64) _, array64 workPtr _] at hm3Prob as (Rnp, hRnp)
  sym =>
    fsteps_nogrp
    ftactic =>
      ffocus [array64 workPtr _] at hm3Prob as (Rnp2, hRnp2)
      refine wp_step_grp0
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          0#64] ⋆ Rnp2)
        (fun _ _ => by sym => fsteps_nogrp; tactic =>
          dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m3a hm3a => ?_
      clear hm3Prob
      sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr hdrNP ⋆ Rnp2)
        (fun _ _ => by sym => fsteps_nogrp; tactic =>
          dsimp only [hdrNP]; dsimp only [ivNInfBits, ivPInfBits, bwenErrBadBuf] at *; framecalc)
        fun _ m3b hm3b => ?_
      clear hm3a
      have h3bFull : Unit → (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr cws ⋆
          array64 workPtr hdrNP ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
          array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
          array64 (workPtr + 400#64) tailW ⋆ Rtail) m3b := fun () => by
        rw [hRnp2, hRnp] at hm3b; unfold ProbMem BwenProbMem BwenProbStruct.toWords
        exact fperm% hm3b
      let tolBits := cws.getD 0 0#64
      let flags := cws.getD 1 0#64
      let certHdr := [tolBits, flags]
      have hmHdr := h3bFull ()
      have hCertHdrSplit : array64 certPtr cws =
          (array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) (cws.drop 2)) := by
        rw [array64_split_at certPtr cws 2 hcwsGe2]
        have htk2 : cws.take 2 = certHdr := by
          dsimp only [certHdr, tolBits, flags]
          match cws, hcwsGe2 with | _ :: _ :: _, _ => rfl
        rw [htk2, show certPtr + BitVec.ofNat 64 (8 * 2) = certPtr + 16#64 from rfl]
      rw [hCertHdrSplit] at hmHdr; dsimp only [certHdr] at hmHdr
      ffocus [array64 certPtr _] at hmHdr as (Rhdr, hRhdr)
      clear hm3b
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_step_grp0 (fun mF => mF = m3b) (fun Jbp hJbp => ?_) (fun _ mF hmF => ?_)
          rotate_left
          · subst mF
            have hmBp := h3bFull ()
            dsimp only [hdrNP] at hmBp
            ffocus [array64 workPtr _] at hmBp as (Rbp, hRbp)
            clear hmHdr
            sym => fsteps; tactic =>
              rw [hRbp] at *
              refine hRet0Cert [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64,
                ps1.n, ps1.p] outInit s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
              dsimp only [ivNInfBits, ivPInfBits, bwenErrBadProb, bwenErrBadBuf] at *; framecalc
          sym =>
            fsteps_nogrp
            all_goals ftactic => try exact rfl
            all_goals ftactic =>
              try exact (hRet0Cert hdrNP
                outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ()))
            ftactic =>
              have htolF : f64IsFinite tolBits = true :=
                (f64IsFinite_iff_expMask tolBits).mpr (by assumption)
              have htolNN : 0 ≤ f64ValRat tolBits := (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
              have hflags13 : flags = 1#64 ∨ flags = 3#64 :=
                flags_eq_1_or_3 (by assumption) (by assumption)
              have hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat :=
                cws_len_of_clen_eq hclen hcwsL hpM hnM (by assumption)
              let doScr : Bool := (flags &&& 2#64) != 0#64
              clear hmHdr
              let reqSzVal : BitVec 64 :=
                if doScr then 400#64 + 2#64 * ps1.n * 8#64 + 3#64 * ps1.p * 8#64 +
                  ((ps1.p + 7#64) &&& ~~~7#64)
                else 400#64 + 2#64 * ps1.n * 8#64
              have hreqSzToNat : reqSzVal.toNat = 400 + 2 * ps1.n.toNat * 8 +
                  (if doScr then 3 * ps1.p.toNat * 8 + bwenAlign8 ps1.p.toNat else 0) :=
                ds_reqSz_toNat doScr hnM hpM
              refine wp_step_val reqSzVal (fun _ _ => ?_) (fun _ => ?_)
              · rcases hflags13 with hfl1 | hfl3
                · have hdsF : doScr = false := by simp [doScr, hfl1]
                  rw [hfl1]; sym => fsteps_nogrp; tactic => exact ⟨rfl, by simp [reqSzVal, hdsF]⟩
                · have hdsT : doScr = true := by simp [doScr, hfl3]
                  rw [hfl3]; sym => fsteps_nogrp; tactic =>
                    exact ⟨rfl, by simp only [reqSzVal, hdsT, ↓reduceIte]; rfl⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hRet0Cert hdrNP
                      outInit s4_0 a2_0 tailW m3b rfl hs4L0 ha2L0 htailL (h3bFull ())
                · ftactic =>
                    have hwReq : reqSzVal.toNat ≤ wlen.toNat := Nat.not_lt.mp (by assumption)
                    rw [hreqSzToNat] at hwReq
                    exact hK m3b htolF htolNN hflags13 hcwsEq hwReq (h3bFull ())

private theorem ds_single_post_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps0 : BwenProbStruct} {outInit : BwenDsOutStruct}
    {R : Mem 64 → Prop} {m2 : Mem 64} {k : Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hplen : plen.toNat = pb.length) (hpb60 : pb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : 8 * wws.length = wb.length) (hwwsGe50 : 50 ≤ wws.length)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hm2Out : (BwenDsOutMem (workPtr + 168#64) outInit ⋆
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆
       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
         0#64] ⋆
       BwenProbMem (workPtr + 64#64) ps0 ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ R)) m2)
    (hK : ∀ (pws : List (BitVec 64)) (ps1 : BwenProbStruct) (pbuf : ProbBufs)
        (Rtail : Mem 64 → Prop) (m3 : Mem 64),
        bytes64 pws = pb → ParsedProbLayout probPtr pws ps1 pbuf → ValidatedMeta ps1 pbuf →
        (∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
            (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
          hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
          (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
            array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
            array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
            array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
          ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
            (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m') →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
          (bytes certPtr cb ⋆
           array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64,
             0#64] ⋆
           BwenDsOutMem (workPtr + 168#64) outInit ⋆
           array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
           array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3 →
        wp Γ Q X k m3) :
    wp Γ Q X (dsSinglePostParseSlice probPtr plen workPtr (workPtr + 64#64) k) m2 := by
  unfold dsSinglePostParseSlice
  let hdr0 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  let F0 : Mem 64 → Prop :=
    bytes certPtr cb ⋆ array64 workPtr hdr0 ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64) tailW ⋆ R
  have hmParse : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆ F0) m2 := fperm% hm2Out
  refine wp_step_grp0
    (fun mF => ∃ psF : BwenProbStruct,
      (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) psF ⋆ F0) mF)
    (fun Jbad hJbad => ?_)
    (fun _ mF ⟨psF, hmF⟩ => by
      dsimp only [F0, hdr0] at hmF
      ffocus [array64 workPtr _] at hmF as (Rbad, hRbad)
      sym => fsteps; tactic =>
        rw [hRbad] at *
        refine work_ds_rejoin_ret0 hRet0 hwwsL hwb60 hwwsGe50
          (hdr := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64, 0#64, 0#64])
          (ps' := psF) (out' := outInit) (s4' := s4_0) (a2' := a2_0) (tail' := tailW)
          rfl hs4L0 ha2L0 htailL ?_
        dsimp only [ivNInfBits, ivPInfBits, bwenErrBadProb, bwenErrBadBuf] at *; framecalc)
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m2 _ X ⟨pb, ps0, _, hmParse, hplen, hpb60,
      fun okP ps1 m3 hm3 _ hokP => ?_⟩)
  cases okP
  · sym => fsteps_nogrp; tactic => exact ⟨ps1, hm3⟩
  obtain ⟨_, hprobNe, pws, pbuf, _, hpwsB, hLay, _, _⟩ := hokP rfl
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLay
  have hBufLens := ds_parsedProbLayout_buf_lens hLay
  let Rtail : Mem 64 → Prop := Rtail0 ⋆ R
  have hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
      (bytes certPtr cb ⋆ array64 workPtr hdr0 ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3 := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ emp) ⋆ F0) m3 :=
      by rw [hpwsB, sep_emp]; exact fperm% hm3
    have h2 := sep_mono hToProb0 h1
    dsimp only [F0] at h2; dsimp only [Rtail]; exact fperm% h2
  have hFromProb : ∀ (F : Mem 64 → Prop) (m' : Mem 64),
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0 ⋆ F) m' →
      (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ F) m' := fun F m' hm' => by
    have h1 := sep_mono hFromProb0
      (fperm% hm' : ((ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0) ⋆ F) m')
    rw [hpwsB, sep_emp] at h1; exact fperm% h1
  have hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes certPtr cb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' tail' m' hh hs ha ht hm'
    have h1 :=
      hFromProb (bytes certPtr cb ⋆ array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' (by dsimp only [Rtail] at hm'; fperm hm')
    exact work_ds_rejoin_bytes hwwsL hwb60 hwwsGe50 hh hs ha ht (fperm% h1)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
        (hValMeta (workPtr + 64#64, ()) m3 _ X ⟨fun h => absurd h hprobNe, fun _ =>
          ⟨ps1, pbuf, _, hm3Prob, fun _ _ => hBufLens, fun okM hokM => ?_⟩⟩)
      cases okM
      · sym => fsteps_nogrp; tactic =>
          exact ⟨ps1, hFromProb F0 m3
            (by dsimp only [Rtail] at hm3Prob; dsimp only [F0]; fperm hm3Prob)⟩
      sym =>
        fsteps_nogrp
        tactic => exact hK pws ps1 pbuf Rtail m3 hpwsB hLay (hokM rfl) hBackAll hm3Prob

public theorem bwen_dual_shard_check_single_bytes_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec) :
    ∀ xs m Q X, bwenDualShardCheckSingleBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_check_single_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hplen, hclen, hwlen, hpb60, hcb60, hwb60, hQ⟩
  refine func_wp_eq (dsSingleSplit_eq probPtr plen certPtr clen workPtr wlen) ?_
  refine ds_single_entry_slice_wp hm hclen hwlen hcb60 hwb60 hQ ?_
  intro cws wws ps0 out0 s4_0 a2_0 tailW m8 hwwsL hwwsGe50 hcwsL hcwsB h8cws hcwsGe2
    hs4L0 ha2L0 htailL hm8Fixed
  refine ds_single_out_init_wp hm8Fixed ?_
  intro m2 hm2Out
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  refine ds_single_post_parse_wp hParse hValMeta hplen hpb60 hwb60 hwwsL hwwsGe50
    hs4L0 ha2L0 htailL hRet0 hm2Out ?_
  intro pws ps1 pbuf Rtail m3 hpwsB hLay hMeta hBackAll hm3Prob
  refine ds_single_post_meta_wp hclen hcwsL hcwsB h8cws hcwsGe2 hs4L0 ha2L0 htailL
    hMeta hRet0 hBackAll hm3Prob ?_
  intro m3b htolF htolNN hflags13 hcwsEq hwReq hm3bFull
  exact ds_single_setup_scr_wp hAddHi hSubLo hSetup hBwenSlice hGrpEval
    hDualFit hPrimalFit hFinalize hScreen hwlen hwwsL hcwsB h8cws
    hs4L0 ha2L0 htailL hpwsB hLay hMeta
    htolF htolNN hflags13 hcwsEq hwReq hRet0 hBackAll hQ hm3bFull rfl rfl rfl rfl

#assert_std3 bwen_dual_shard_check_single_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingle
