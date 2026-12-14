/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.EntryWorkerReduce`: Worker & Reducer Entrypoint WP Proofs (`<= std3`)

Verifies `bwen_dual_shard_worker_bytes` and `bwen_dual_shard_reduce_bytes` (`bwen_dual_shard.h`)
with `0` `sorry` and `0` `maxHeartbeats` overrides.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Byte / Word / Header Helpers -/

public theorem wp_bind_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hm : P m) (h : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  h m hm

public theorem wp_step_grp0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bs : Tup Cont [[]] → Blocks Val Cont rs [[]]} {e : Tup Cont [[]] → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (he : ∀ J : Cont [], (∀ m', P m' → J () m') → wp Γ Q X (e (J, ())) m)
    (hb : ∀ J : Cont [], ∀ m', P m' → wp Γ Q X ((bs (J, ())).get .here ()) m') :
    wp Γ Q X (.group bs e) m :=
  wp_join_group (ts := []) (fun _ m' => P m') (fun J _ m' hm' => hb J m' hm')
    (fun J hJ => he J fun m' hm' => hJ () m' hm')

public theorem wp_step_val {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bs : Tup Cont [[t]] → Blocks Val Cont rs [[t]]} {e : Tup Cont [[t]] → Expr Val Cont rs}
    (v0 : Val t)
    (he : ∀ J : Cont [t], (∀ v m', m' = m ∧ v = v0 → J (v, ()) m') → wp Γ Q X (e (J, ())) m)
    (hb : ∀ J : Cont [t], wp Γ Q X ((bs (J, ())).get .here (v0, ())) m) :
    wp Γ Q X (.group bs e) m :=
  wp_join_group (ts := [t]) (fun (v, ()) m' => m' = m ∧ v = v0)
    (fun J (_v, ()) _m' ⟨hm', hv⟩ => hm' ▸ hv ▸ hb J)
    (fun J hJ => he J fun v m' h => hJ (v, ()) m' h)

public theorem array64_to_bytes_take8 {ws : List (BitVec 64)} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    (h8 : 8 ≤ ws.length)
    (hws : ws.take 8 = [w0, w1, w2, w3, w4, w5, w6, w7]) :
    (bytes64 ws).take 64 = bytes64 [w0, w1, w2, w3, w4, w5, w6, w7] := by
  have hba : ∀ a b : List (BitVec 64), bytes64 (a ++ b) = bytes64 a ++ bytes64 b := fun a b => by
    unfold bytes64; exact List.flatMap_append
  have hsp := List.take_append_drop 8 ws
  rw [← hsp, hba, List.take_append_of_le_length (by rw [bytes64_length, List.length_take]; omega),
    hws, List.take_of_length_le (by rw [bytes64_length]; simp)]

public theorem mod8_of_or_and7_ds (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat] at h1
  have h7 : (7 : Nat) % 2 ^ 64 = 7 := by decide
  rw [h7] at h1
  have hlt : (a.toNat ||| b.toNat) &&& 7 = 0 := h1
  have hmod : (a.toNat ||| b.toNat) % 8 = 0 := by
    rwa [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hlt
  have hdiv : 8 ∣ (a.toNat ||| b.toNat) := Nat.dvd_of_mod_eq_zero hmod
  -- bit 0, 1, 2 of `a ||| b` are 0 -> bit 0, 1, 2 of `b` are 0
  have hb0 : b.toNat % 8 = (b.toNat &&& 7) := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [hb0]
  have hand : (b.toNat &&& 7) = 0 := by
    have : ((a.toNat ||| b.toNat) &&& 7) = 0 := hlt
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun x => x.testBit k) this
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
    cases h7k : (7 : Nat).testBit k <;> simp [h7k] at hk ⊢
    exact hk.2
  exact hand

public theorem bytes64_length_ds (ws : List (BitVec 64)) : (bytes64 ws).length = 8 * ws.length :=
  bytes64_length ws

public theorem array64_split_two {p : BitVec 64} {ws : List (BitVec 64)} {k : Nat}
    (hk : k ≤ ws.length) :
    array64 p ws = (array64 p (ws.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) :=
  array64_split_at p ws k hk

public theorem array64_rejoin_three {p : BitVec 64} {a b c : List (BitVec 64)} :
    (array64 p a ⋆ array64 (p + BitVec.ofNat 64 (8 * a.length)) b ⋆
      array64 (p + BitVec.ofNat 64 (8 * (a.length + b.length))) c) =
    array64 p (a ++ b ++ c) := by
  rw [array64_append p (a ++ b) c, array64_append p a b, List.length_append]

public theorem bwenDsAlign8_bv_eq (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~(7 : BitVec 64)).toNat = bwenAlign8 x.toNat := by
  unfold bwenAlign8
  have hadd : (x + 7#64).toNat = x.toNat + 7 := bv64_add_toNat x 7#64 (by simp; omega)
  have hand := bv64_and_not_pow2_sub1_toNat 3 (by decide) (x + 7#64)
  change ((x + 7#64) &&& ~~~(BitVec.ofNat 64 (2 ^ 3 - 1))).toNat = _
  rw [hand, hadd]; omega

public theorem decodeShardHdr_of_list (s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 64) :
    decodeShardHdr [s0, s1, s2, s3, s4, s5, s6, s7] =
      some ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := rfl

public theorem decodeOutHdr_of_list (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    decodeOutHdr [w0, w1, w2, w3, w4, w5, w6, w7] =
      some ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := rfl

public theorem finSum_step_ds {m : Nat} (t : Nat) (ht : t < m) (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < t + 1 then f k else 0) =
      finSum (fun k : Fin m => if k.val < t then f k else 0) + f ⟨t, ht⟩ := by
  have h1 : finSum (fun k : Fin m => if k.val < t + 1 then f k else 0) =
      rangeSum 0 (t + 1) f := by
    unfold rangeSum; exact finSum_congr fun k => by simp
  have h2 : finSum (fun k : Fin m => if k.val < t then f k else 0) =
      rangeSum 0 t f := by
    unfold rangeSum; exact finSum_congr fun k => by simp
  rw [h1, h2, rangeSum_step (p := m) (Nat.zero_le t) ht]

public theorem rangeSum_update {p : Nat} {g0 g : Nat} (hle : g0 ≤ g) (hlt : g < p)
    (f : Fin p → Rat) (v : Rat) :
    rangeSum g0 (g + 1) (fun k : Fin p => if k.val = g then v else f k) =
      rangeSum g0 g f + v := by
  rw [rangeSum_step (p := p) hle hlt]
  have hcongr : rangeSum g0 g (fun k : Fin p => if k.val = g then v else f k) = rangeSum g0 g f :=
    rangeSum_congr fun k _ hk2 => by simp [Nat.ne_of_lt hk2]
  rw [hcongr]; simp

private theorem uint8_roundtrip_i8 (b : UInt8) :
    Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := by
  cases b with | ofBitVec b => revert b; decide

public theorem bytesOf_i8_length (xs : List (BitVec 8)) :
    (bytesOf (t := i8) xs).length = xs.length := by
  simpa [i8, Ty.bytes, Ty.size] using bytesOf_length (t := i8) xs

public theorem bytesOf_i8_map_toBitVec (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt ++
      bytesOf (t := i8) (bs.map UInt8.toBitVec) = b :: bs
    rw [uint8_roundtrip_i8 b, ih]; rfl

public theorem dsOutMem_split4 (p : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem p o =
      (array64 p [o.D_lo, o.P_hi, o.gap_hi, o.rad_hi] ⋆
       array64 (p + 32#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n,
         o.partial_conj_hi, o.partial_reg_hi] ⋆
       array64 (p + 88#64) [o.pS4, o.pA2_4, o.pCacheVlo, o.pCacheVhi, o.pCacheCn,
         o.pScreenOut, o.screenBase] ⋆
       array64 (p + 144#64) [o.certified, o.screenedCount, o.errCode]) := by
  unfold BwenDsOutMem BwenDsOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp)]; simp only [List.take, List.drop]
  rw [array64_split_at (p + BitVec.ofNat 64 (8 * 4)) _ 7 (by simp)];
    simp only [List.take, List.drop]
  rw [array64_split_at (p + BitVec.ofNat 64 (8 * 4) + BitVec.ofNat 64 (8 * 7)) _ 7 (by simp)]
  simp only [List.take, List.drop]
  have h1 : p + BitVec.ofNat 64 (8 * 4) = p + 32#64 := rfl
  have h2 : p + 32#64 + BitVec.ofNat 64 (8 * 7) = p + 88#64 := by bv_omega
  have h3 : p + 88#64 + BitVec.ofNat 64 (8 * 7) = p + 144#64 := by bv_omega
  rw [h1, h2, h3]; ac_rfl

public theorem ds_parsedProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs}
    (hlay : ParsedProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧
    pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧
    pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧
    pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  have hsz' := hsz
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
  dsimp only [bwenWireHdrBytes] at hsz'
  have hlenEq : pws.length =
      if ng = 0 then 8 + n * p + n + 5 * p
      else 8 + n * p + n + 5 * p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8 + ng := by
    by_cases h0 : ng = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by dsimp only [ng] at h0; omega
      simp only [hngt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]; dsimp only [n, p, ng] at *; omega
    · have hgt : ps.nGroups.toNat > 0 := by dsimp only [ng] at h0; omega
      simp only [hgt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ps.nGroups.toNat + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ps.nGroups.toNat * 4)
      dsimp only [n, p, ng] at *; omega
  have hCoreGe : 8 + ps.n.toNat * ps.p.toNat + ps.n.toNat + 5 * ps.p.toNat ≤ pws.length := by
    by_cases h0 : ng = 0 <;> simp only [h0, ↓reduceIte] at hlenEq <;>
      dsimp only [n, p, ng] at hlenEq <;> omega
  refine ⟨by rw [hxW]; simp; omega, by rw [hyW]; simp; omega, by rw [hlpW]; simp; omega,
    by rw [hlnW]; simp; omega, by rw [hrhoW]; simp; omega, by rw [hloW]; simp; omega,
    by rw [hhiW]; simp; omega, fun hpos _ => ?_⟩
  have hne0 : ng ≠ 0 := by dsimp only [ng]; omega
  simp only [hne0, ↓reduceIte] at hlenEq
  obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos
  have h1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
  have h2 := bwenAlign8_div8_mul8 (ng * 4)
  have hGpLen : ng + 1 ≤ 2 * (bwenAlign8 ((ng + 1) * 4) / 8) := by
    dsimp only [bwenAlign8] at h1 ⊢; omega
  have hGkLen : ng ≤ 2 * (bwenAlign8 (ng * 4) / 8) := by
    dsimp only [bwenAlign8] at h2 ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hgpW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega
  · rw [hgkW, List.length_take, unpackU64ToU32_length, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega
  · rw [hgwW, List.length_take, List.length_drop]
    dsimp only [n, p, ng] at *; omega

public theorem array_i8_eq_bytes (a : BitVec 64) (xs : List (BitVec 8)) (h : xs.length ≤ 2 ^ 64) :
    array (t := i8) a xs = bytes a (bytesOf (t := i8) xs) := by
  have h1 : i8.bytes * xs.length ≤ 2 ^ 64 := by simpa [i8, Ty.bytes, Ty.size] using h
  funext m; exact propext ⟨fun hm => (array_eq_bytesOf (t := i8) a xs h1 hm).symm,
    fun hm => by rw [bytes] at hm; rw [← hm]; exact array_bytes (t := i8) a xs h1⟩

public theorem bytes_eq_array_i8 (a : BitVec 64) (bs : List UInt8) (h : bs.length ≤ 2 ^ 64) :
    bytes a bs = array (t := i8) a (bs.map UInt8.toBitVec) := by
  rw [array_i8_eq_bytes a (bs.map UInt8.toBitVec) (by simpa using h), bytesOf_i8_map_toBitVec]

/-! ## 2. Worker Mode Sub-Slices (`col_mode` & `group_mode`) -/

private c0_subexpr! dsWorkerColSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_call, to_jnz, jnzT,
   to_jnz, jnzT]

private c0_subexpr! dsWorkerGrpSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_call, to_jnz, jnzT,
   to_jnz, jnzF]

private theorem ds_worker_col_mode_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr workPtr wlen sStart sEnd radHi modeFlag : BitVec 64} {doScr : Bool}
    {pb rb wb : List UInt8} {pws rws wws reqHdr betaWs thetaWs s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out1 : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m4 : Mem 64}
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hwlen : wlen.toNat = wb.length) (hwwsL : 8 * wws.length = wb.length)
    (hwb60 : wb.length < 2 ^ 60) (hwwsGe50 : 50 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hrwsB : bytes64 rws = rb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (hrwsEq : rws.length = 4 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (rws.drop 4).take ps1.p.toNat)
    (hthetaEq : thetaWs = (rws.drop (4 + ps1.p.toNat)).take ps1.n.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hs0 : sStart = rws.getD 0 0#64) (hs1 : sEnd = rws.getD 1 0#64)
    (hfl : modeFlag = (rws.getD 2 0#64 &&& 1#64)) (hMode1 : modeFlag = 1#64)
    (hsLt : sStart.toNat < sEnd.toNat)
    (hCtx : DualCtxSound ps1.n.toNat thetaWs out1)
    (hpS4 : out1.pS4 = workPtr + 336#64) (hpA2 : out1.pA2_4 = workPtr + 368#64)
    (hpCV1 : out1.pCacheVlo = 0#64) (hpCV2 : out1.pCacheVhi = 0#64)
    (hpCN : out1.pCacheCn = 0#64) (hpScr : out1.pScreenOut = 0#64)
    (hReqSplit : bytes reqPtr rb =
      (array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
       array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs))
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Req : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
          array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsWorkerWitness pb rb wb') →
        Q (rc, ()) m')
    (hm4 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
        array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
        BwenDsOutMem (workPtr + 168#64) out1 ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m4) :
    wp Γ Q X (dsWorkerColSub workPtr wlen 400#64 (workPtr + 64#64) (workPtr + 168#64) ps1.p
      sStart sEnd radHi modeFlag doScr (reqPtr + 32#64) (reqPtr + 32#64 + ps1.p * 8#64)) m4 := by
  unfold dsWorkerColSub
  have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  refine wp_step_grp0 (fun mF => mF = m4) (fun Jbad hJbad => ?_) (fun _ mF hmF => by
    subst hmF; sym => fsteps; tactic =>
      exact hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
        out1 s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL
        (by dsimp only [ivPInfBits, bwenErrBadBuf] at *; framecalc))
  have hm4U := hm4
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm4U
  sym =>
    fsteps_nogrp
    · tactic => exact rfl
    · tactic => exact rfl
    · ftactic =>
        have hng0 : ps1.nGroups = 0#64 := by assumption
        have hsEndLeP : sEnd.toNat ≤ ps1.p.toNat := by omega
        clear hm4U
        sym =>
          fstep
          ftactic =>
            have hJslice : ∀ (outS : BwenDsOutStruct) (scrBs : List (BitVec 8))
                (tailRest : List (BitVec 64)) (mS : Mem 64),
                outS.inv_1mc_hi = out1.inv_1mc_hi → outS.ct_hi = out1.ct_hi →
                outS.eta_n = out1.eta_n →
                outS.pS4 = workPtr + 336#64 → outS.pA2_4 = workPtr + 368#64 →
                outS.pCacheVlo = 0#64 → outS.pCacheVhi = 0#64 → outS.pCacheCn = 0#64 →
                (outS.pScreenOut ≠ 0#64 →
                  outS.screenBase = sStart ∧ sEnd.toNat - sStart.toNat ≤ scrBs.length ∧
                  outS.pScreenOut = workPtr + 400#64 ∧ scrBs.length % 8 = 0 ∧
                  scrBs.length / 8 + tailRest.length = wws.length - 50) →
                (outS.pScreenOut = 0#64 → tailRest = tailW) →
                (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                  array64 (reqPtr + 32#64) betaWs ⋆
                  array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                    bwenErrBadBuf] ⋆
                  BwenDsOutMem (workPtr + 168#64) outS ⋆
                  DsAuxMem outS ⟨s4_0, a2_0, [], [], [], scrBs⟩ ⋆
                  array64 (workPtr + 400#64 +
                    BitVec.ofNat 64 (if outS.pScreenOut = 0#64 then 0 else scrBs.length)) tailRest ⋆
                  Rtail) mS →
                J () mS := by
              intro outS scrBs tailRest mS h1 h2 h3 hs4p ha2p hc1 hc2 hc3 hscrNe hscrEq hmS
              apply hJ () mS
              have hCtxS : DualCtxSound ps1.n.toNat thetaWs outS := by
                have := hCtx; unfold DualCtxSound at this ⊢; rwa [← h1, ← h2, ← h3] at this
              have hRejoinTail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
                  DsOutMetaEq out' outS → ab'.scrBs.length = scrBs.length →
                  (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                    array64 (reqPtr + 32#64) betaWs ⋆
                    array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                    array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                      bwenErrBadBuf] ⋆
                    BwenDsOutMem (workPtr + 168#64) out' ⋆
                    DsAuxMem out' ab' ⋆
                    array64 (workPtr + 400#64 +
                      BitVec.ofNat 64 (if outS.pScreenOut =
                        0#64 then 0 else scrBs.length)) tailRest ⋆
                    Rtail) m' →
                  ∃ tail' : List (BitVec 64), tail'.length = wws.length - 50 ∧
                    (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                      array64 (reqPtr + 32#64) betaWs ⋆
                      array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                      array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                        bwenErrBadBuf] ⋆
                      BwenDsOutMem (workPtr + 168#64) out' ⋆
                      array64 (workPtr + 336#64) ab'.s4Ws ⋆ array64 (workPtr + 368#64) ab'.a2Ws ⋆
                      array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
                intro out' ab' m' hme' hscrL' hm'
                by_cases hs0' : outS.pScreenOut = 0#64
                · have hs0'' : out'.pScreenOut = 0#64 := hme'.2.2.2.2.2.2.2.2.1.trans hs0'
                  have hc0' : out'.pCacheVlo = 0#64 := hme'.2.2.2.2.2.1.trans hc1
                  have htr := hscrEq hs0'
                  unfold DsAuxMem at hm'
                  simp only [hs0', hs0'', hc0', ↓reduceIte, sep_emp, BitVec.add_zero] at hm'
                  rw [hme'.2.2.2.1, hs4p, hme'.2.2.2.2.1, ha2p, htr] at hm'
                  exact ⟨tailW, htailL, sep_cast hm' (by ac_rfl)⟩
                · obtain ⟨_, _, hpEq, hmod8, hsumL⟩ := hscrNe hs0'
                  have hsNe' : out'.pScreenOut ≠ 0#64 := fun h =>
                    hs0' (hme'.2.2.2.2.2.2.2.2.1.symm.trans h)
                  have hc0' : out'.pCacheVlo = 0#64 := hme'.2.2.2.2.2.1.trans hc1
                  have hsc64 : ab'.scrBs.length ≤ 2 ^ 64 := by omega
                  obtain ⟨scrWs, hscrWsL, hscrWsB⟩ :=
                    GrindCheckers.Common.exists_words64 (scrBs.length / 8) (bytesOf (t :=
                      i8) ab'.scrBs)
                      (by rw [bytesOf_i8_length]; omega)
                  unfold DsAuxMem at hm'
                  simp only [hs0', hsNe', hc0', ↓reduceIte, sep_emp] at hm'
                  rw [hme'.2.2.2.1, hs4p, hme'.2.2.2.2.1, ha2p,
                      hme'.2.2.2.2.2.2.2.2.1, hpEq] at hm'
                  rw [array_i8_eq_bytes _ ab'.scrBs hsc64, ← hscrWsB,
                      ← array64_eq_bytes _ scrWs (by omega)] at hm'
                  refine ⟨scrWs ++ tailRest, by simp [hscrWsL]; omega, ?_⟩
                  rw [array64_append (workPtr + 400#64) scrWs tailRest,
                      show 8 * scrWs.length = scrBs.length by omega]
                  exact sep_cast hm' (by ac_rfl)
              sym =>
                fsteps_nogrp
                ftactic =>
                  let Rsl : Mem 64 → Prop :=
                    array64 reqPtr reqHdr ⋆
                    array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                      bwenErrBadBuf] ⋆
                    array64 (workPtr + 400#64 +
                      BitVec.ofNat 64 (if outS.pScreenOut =
                        0#64 then 0 else scrBs.length)) tailRest ⋆
                    Rtail
                  have hmSl : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                    array64 (reqPtr + 32#64) betaWs ⋆
                      array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                      BwenDsOutMem (workPtr + 168#64) outS ⋆
                      DsAuxMem outS ⟨s4_0, a2_0, [], [], [], scrBs⟩ ⋆ Rsl) mS :=
                    sep_cast hmS (by dsimp only [Rsl]; ac_rfl)
                  refine head_wp_call
                    (vs := (workPtr + 64#64, sStart, sEnd, reqPtr + 32#64,
                      reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                    (hBwenSlice (workPtr + 64#64, sStart, sEnd, reqPtr + 32#64,
                      reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64,
                        ()) mS _ X ⟨ps1, pbuf, betaWs, thetaWs, outS,
                      ⟨s4_0, a2_0, [], [], [], scrBs⟩, Rsl, hmSl,
                      hMeta, hCtxS, hbetaL, Nat.le_of_lt hsLt, hsEndLeP, hs4L0, ha2L0,
                      fun hne => absurd hc1 hne,
                      fun hne => let ⟨hb, hl, _⟩ := hscrNe hne
                      ⟨by rw [hb]; exact Nat.le_refl _, by rw [hb]; exact hl⟩,
                      fun okB out2 ab2 m5 hme2 hs42 ha22 _ _ _ hscrL2 hm5 hokB => ?_⟩)
                  obtain ⟨tail', htail'L, hm5J⟩ :=
                    hRejoinTail out2 ab2 m5 hme2 hscrL2 (sep_cast hm5 (by dsimp only [Rsl]; ac_rfl))
                  obtain ⟨Rwr, hRwr, hmWr⟩ :
                      ∃ Rwr : Mem 64 → Prop,
                        Rwr = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                          array64 (reqPtr + 32#64) betaWs ⋆
                          array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                          array64 (workPtr + 336#64) ab2.s4Ws ⋆
                            array64 (workPtr + 368#64) ab2.a2Ws ⋆
                          array64 (workPtr + 400#64) tail' ⋆ Rtail) ∧
                        (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                          bwenErrBadBuf] ⋆
                          array64 (workPtr + 168#64) [out2.D_lo, out2.P_hi, out2.gap_hi,
                            out2.rad_hi,
                            out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
                            out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
                            out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
                            out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
                              Rwr) m5 := by
                    refine ⟨_, rfl, ?_⟩
                    unfold BwenDsOutMem BwenDsOutStruct.toWords at hm5J
                    exact sep_cast hm5J (by ac_rfl)
                  clear hm5J hm5
                  cases okB
                  · sym =>
                      fsteps; tactic =>
                        rw [hRwr] at *
                        refine hRet0Req
                          [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, out2.errCode]
                          out2 ab2.s4Ws ab2.a2Ws tail' _ rfl hs42 ha22 htail'L ?_
                        dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, ivPInfBits,
                          bwenErrBadBuf] at *
                        framecalc
                  obtain ⟨hConj2F, hReg2F, hColsB, hSliceB⟩ := hokB rfl
                  have hDoneOk : ∀ mW : Mem 64,
                      (array64 workPtr [1#64, sStart, sEnd, modeFlag, out2.partial_conj_hi,
                          out2.partial_reg_hi, out2.screenedCount, bwenErrOk] ⋆
                        array64 (workPtr + 168#64) [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
                          out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
                          out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
                          out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
                          out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
                            Rwr) mW →
                      Q (1#64, ()) mW := fun mW hmW => by
                    rw [hRwr] at hmW
                    let hdrOk : List (BitVec 64) :=
                      [1#64, sStart, sEnd, modeFlag, out2.partial_conj_hi,
                       out2.partial_reg_hi, out2.screenedCount, bwenErrOk]
                    have hm5W : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
                        array64 workPtr hdrOk ⋆ BwenDsOutMem (workPtr + 168#64) out2 ⋆
                        array64 (workPtr + 336#64) ab2.s4Ws ⋆ array64 (workPtr + 368#64) ab2.a2Ws ⋆
                        array64 (workPtr + 400#64) tail' ⋆ Rtail) mW := by
                      rw [hReqSplit]; unfold BwenDsOutMem BwenDsOutStruct.toWords
                      exact sep_cast hmW (by dsimp only [hdrOk]; ac_rfl)
                    obtain ⟨wb', hl', htk64, hm'⟩ :=
                      hBackAll hdrOk out2 ab2.s4Ws ab2.a2Ws tail' mW rfl hs42 ha22 htail'L hm5W
                    exact hQ 1#64 wb' mW hl' (Or.inr rfl) hm' fun _ =>
                      ⟨pws, rws, hdrOk, probPtr, ps1, pbuf,
                       ⟨1#64, sStart, sEnd, modeFlag, out2.partial_conj_hi,
                        out2.partial_reg_hi, out2.screenedCount, bwenErrOk⟩,
                       hpwsB, hrwsB, htk64.symm, rfl, hLay, hMeta, hrwsEq,
                       rfl, rfl, hs0, hs1, hfl, hsLt, hConj2F, hReg2F, hthetaEq ▸ hCtx.2.1,
                       Or.inl ⟨hMode1, hng0, hsEndLeP, hbetaEq ▸ hColsB,
                         hbetaEq ▸ hthetaEq ▸ hSliceB⟩⟩
                  sym =>
                    fsteps
                    tactic =>
                      refine hDoneOk _ (by
                        dsimp only [ivPInfBits, bwenErrOk, bwenErrBadBuf] at *; framecalc)
            clear hJ
            by_cases hds : doScr = true
            · subst hds
              obtain ⟨Rscr, hRscr, hmScr⟩ :
                  ∃ Rscr : Mem 64 → Prop,
                    Rscr = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                      array64 (reqPtr + 32#64) betaWs ⋆
                      array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                      array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                        bwenErrBadBuf] ⋆
                      array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                      array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                    (array64 (workPtr + 168#64) [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
                        out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
                        out1.partial_conj_hi, out1.partial_reg_hi, out1.pS4, out1.pA2_4,
                        out1.pCacheVlo, out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut,
                        out1.screenBase, out1.certified, out1.screenedCount, out1.errCode] ⋆
                          Rscr) m4 := by
                refine ⟨_, rfl, ?_⟩
                unfold BwenDsOutMem BwenDsOutStruct.toWords at hm4
                exact sep_cast hm4 (by ac_rfl)
              clear hm4
              sym =>
                fsteps_nogrp
                · tactic =>
                    rw [hRscr] at hmScr
                    exact hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                      bwenErrBadBuf]
                      out1 s4_0 a2_0 tailW m4 rfl hs4L0 ha2L0 htailL
                      (by
                        unfold BwenDsOutMem BwenDsOutStruct.toWords
                        exact sep_cast hmScr (by ac_rfl))
                · tactic =>
                    let outS : BwenDsOutStruct :=
                      { out1 with pScreenOut := workPtr + 400#64, screenBase := sStart, rad_hi :=
                        radHi }
                    let scrBytes : Nat := bwenAlign8 (sEnd.toNat - sStart.toNat)
                    let scrW : Nat := scrBytes / 8
                    have hscrFit : scrW ≤ tailW.length := by
                      have hle : ¬(wlen.toNat <
                        (400#64 + ((sEnd - sStart + 7#64) &&& ~~~(7 : BitVec 64))).toNat) := by
                          assumption
                      have hsub : (sEnd - sStart).toNat = sEnd.toNat - sStart.toNat :=
                        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
                      have hal := bwenDsAlign8_bv_eq (sEnd - sStart) (by omega)
                      rw [hsub] at hal
                      have hadd400 : (400#64 +
                        ((sEnd - sStart + 7#64) &&& ~~~(7 : BitVec 64))).toNat =
                          400 + bwenAlign8 (sEnd.toNat - sStart.toNat) := by
                        have h400 : (400#64).toNat = 400 := rfl
                        rw [bv64_add_toNat 400#64 _ (by rw [hal, h400]; unfold bwenAlign8; omega),
                          hal, h400]
                      rw [hadd400] at hle
                      dsimp only [scrW, scrBytes]; unfold bwenAlign8 at hle ⊢; omega
                    let scrBs : List (BitVec 8) := (bytes64 (tailW.take scrW)).map UInt8.toBitVec
                    have hscrBsL : scrBs.length = scrBytes := by
                      simp only [scrBs, List.length_map, bytes64_length_ds, List.length_take,
                        Nat.min_eq_left hscrFit]
                      dsimp only [scrW, scrBytes]; unfold bwenAlign8; omega
                    by_cases hp0 : workPtr + 400#64 = 0#64
                    · have hLift0 : ∀ m' : Mem 64,
                        (BwenDsOutMem (workPtr + 168#64) outS ⋆ Rscr) m' →
                          (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                            array64 (reqPtr + 32#64) betaWs ⋆
                            array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                            array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                              bwenErrBadBuf] ⋆
                            BwenDsOutMem (workPtr + 168#64) outS ⋆
                            DsAuxMem outS ⟨s4_0, a2_0, [], [], [], []⟩ ⋆
                            array64 (workPtr + 400#64 +
                              BitVec.ofNat 64 (if outS.pScreenOut =
                                0#64 then 0 else ([] : List (BitVec 8)).length)) tailW ⋆
                            Rtail) m' := fun m' hmPost => by
                        rw [hRscr] at hmPost
                        have hps0 : outS.pScreenOut = 0#64 := hp0
                        have hcv0 : outS.pCacheVlo = 0#64 := hpCV1
                        unfold DsAuxMem
                        simp only [hcv0, hps0, ↓reduceIte, sep_emp, BitVec.add_zero]
                        rw [hpS4, hpA2]; exact sep_cast hmPost (by ac_rfl)
                      exact hJslice outS [] tailW _ rfl rfl rfl hpS4 hpA2 hpCV1 hpCV2 hpCN
                        (fun hne => absurd hp0 hne) (fun _ => rfl)
                        (hLift0 _ (by
                          dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outS]; framecalc))
                    · have hpNe : outS.pScreenOut ≠ 0#64 := hp0
                      have hLift1 : ∀ m' : Mem 64,
                        (BwenDsOutMem (workPtr + 168#64) outS ⋆ Rscr) m' →
                          (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                            array64 (reqPtr + 32#64) betaWs ⋆
                            array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                            array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                              bwenErrBadBuf] ⋆
                            BwenDsOutMem (workPtr + 168#64) outS ⋆
                            DsAuxMem outS ⟨s4_0, a2_0, [], [], [], scrBs⟩ ⋆
                            array64 (workPtr + 400#64 +
                              BitVec.ofNat 64 (if outS.pScreenOut =
                                0#64 then 0 else scrBs.length)) (tailW.drop scrW) ⋆
                            Rtail) m' := fun m' hmPost => by
                        rw [hRscr] at hmPost
                        have hcv0 : outS.pCacheVlo = 0#64 := hpCV1
                        unfold DsAuxMem; simp only [hcv0, hpNe, ↓reduceIte, sep_emp]
                        rw [hpS4, hpA2]
                        rw [array64_split_at (workPtr + 400#64) tailW scrW hscrFit,
                            array64_eq_bytes _ (tailW.take scrW) (by simp; omega),
                            bytes_eq_array_i8 _ _
                              (by rw [bytes64_length_ds]; simp; omega)] at hmPost
                        rw [show 8 * scrW = scrBytes by
                          dsimp only [scrW, scrBytes]; unfold bwenAlign8; omega] at hmPost
                        rw [hscrBsL]
                        exact sep_cast hmPost (by dsimp only [outS, scrBs]; ac_rfl)
                      exact hJslice outS scrBs (tailW.drop scrW) _ rfl rfl rfl
                        hpS4 hpA2 hpCV1 hpCV2 hpCN
                        (fun _ =>
                          ⟨rfl, by rw [hscrBsL]; dsimp only [scrBytes]; unfold bwenAlign8; omega,
                            rfl,
                          by rw [hscrBsL]; dsimp only [scrBytes]; unfold bwenAlign8; omega,
                          by rw [hscrBsL, List.length_drop, htailL]
                             have h8le : scrW ≤ wws.length - 50 := by omega
                             dsimp only [scrW, scrBytes] at h8le ⊢; unfold bwenAlign8 at h8le ⊢
                             omega⟩)
                        (fun h0 => absurd h0 hp0)
                        (hLift1 _ (by
                          dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outS]; framecalc))
            · have hdsF : doScr = false := Bool.eq_false_iff.mpr hds
              subst hdsF
              sym =>
                fsteps_nogrp
                tactic =>
                  refine hJslice out1 [] tailW m4 rfl rfl rfl hpS4 hpA2 hpCV1 hpCV2 hpCN
                    (fun hne => absurd hpScr hne) (fun _ => rfl) ?_
                  unfold DsAuxMem; simp only [hpCV1, hpScr, ↓reduceIte, sep_emp, BitVec.add_zero]
                  rw [hpS4, hpA2]; exact sep_cast hm4 (by ac_rfl)

private theorem ds_worker_grp_mode_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr workPtr sStart sEnd modeFlag : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws reqHdr betaWs thetaWs s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out1 : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hpwsB : bytes64 pws = pb) (hrwsB : bytes64 rws = rb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (hrwsEq : rws.length = 4 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (rws.drop 4).take ps1.p.toNat)
    (hthetaEq : thetaWs = (rws.drop (4 + ps1.p.toNat)).take ps1.n.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hs0 : sStart = rws.getD 0 0#64) (hs1 : sEnd = rws.getD 1 0#64)
    (hfl : modeFlag = (rws.getD 2 0#64 &&& 1#64)) (hMode0 : modeFlag = 0#64)
    (hsLt : sStart.toNat < sEnd.toNat)
    (hCtx : DualCtxSound ps1.n.toNat thetaWs out1)
    (hpS4 : out1.pS4 = workPtr + 336#64) (hpA2 : out1.pA2_4 = workPtr + 368#64)
    (hpCV1 : out1.pCacheVlo = 0#64) (hpScr : out1.pScreenOut = 0#64)
    (hReqSplit : bytes reqPtr rb =
      (array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
       array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs))
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hRet0Req : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
          array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsWorkerWitness pb rb wb') →
        Q (rc, ()) m')
    (hm4 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
        array64 (reqPtr + 32#64) betaWs ⋆ array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
        BwenDsOutMem (workPtr + 168#64) out1 ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ Rtail) m4) :
    wp Γ Q X (dsWorkerGrpSub workPtr (workPtr + 64#64) (workPtr + 168#64)
      sStart sEnd modeFlag (reqPtr + 32#64) (reqPtr + 32#64 + ps1.p * 8#64)) m4 := by
  unfold dsWorkerGrpSub
  have hpM := hMeta.2.2.2.1; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hm4U := hm4
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm4U
  sym =>
    fstep
    ftactic =>
      have hJng : ∀ ngBv : BitVec 64, ngBv.toNat = psEffNg ps1 → J (ngBv, ()) m4 := by
        intro ngBv hngN
        apply hJ (ngBv, ()) m4
        sym =>
          fsteps_nogrp
          · ftactic =>
              sym => fsteps; tactic =>
                refine hRet0Req
                  [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
                  out1 s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
                dsimp only [ivPInfBits, bwenErrBadBuf] at *; framecalc
          · ftactic =>
              have hsEndNg : sEnd.toNat ≤ psEffNg ps1 := by omega
              refine wp_loop_inv (ts := [f64, f64, i64])
                (fun (totConj, totReg, g, ()) mG =>
                  sStart.toNat ≤ g.toNat ∧ g.toNat ≤ sEnd.toNat ∧
                  f64IsFinite totConj = true ∧ f64IsFinite totReg = true ∧
                  (∀ gc : Nat, sStart.toNat ≤ gc → gc < g.toNat →
                    ∀ j : Nat, psGrpStart ps1 pbuf gc ≤ j → j < psGrpEnd ps1 pbuf gc →
                      ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
                      ColBoxFeas pbuf j (betaWs.getD j 0#64)) ∧
                  (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
                    GroupSliceCertified P betaWs thetaWs sStart.toNat g.toNat totConj totReg) ∧
                  ∃ (outG : BwenDsOutStruct) (s4G a2G : List (BitVec 64)),
                    DsOutMetaEq outG out1 ∧ s4G.length = 4 ∧ a2G.length = 4 ∧
                    (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                      array64 (reqPtr + 32#64) betaWs ⋆
                      array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                      array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                        bwenErrBadBuf] ⋆
                      BwenDsOutMem (workPtr + 168#64) outG ⋆
                      array64 (workPtr + 336#64) s4G ⋆ array64 (workPtr + 368#64) a2G ⋆
                      array64 (workPtr + 400#64) tailW ⋆ Rtail) mG)
                (fun (_, _, g, ()) _ => sEnd.toNat - g.toNat)
                (fun Jg hJg => by
                  sym => fsteps_nogrp; tactic =>
                    have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                    refine ⟨Nat.le_refl _, by omega, f64IsFinite_zero, f64IsFinite_zero,
                      fun _ h1 h2 => by omega, fun P _ =>
                        ⟨f64IsFinite_zero, f64IsFinite_zero,
                         ⟨fun _ => 0, fun _ h1 h2 => by omega, by rw [rangeSum_empty, hz0]; decide⟩,
                         ⟨fun _ => 0, fun _ h1 h2 => by omega, by
                           rw [rangeSum_empty, hz0]; decide⟩⟩,
                      out1, s4_0, a2_0, dsOutMetaEq_refl out1, hs4L0, ha2L0,
                        sep_cast hm4 (by ac_rfl)⟩)
                (fun Jg (totConj, totReg, g, ()) mG hinvG ihG => ?_)
              rcases hinvG with ⟨hgLo, hgHi, htcF, htrF, hColsG, hGrpCert,
                outG, s4G, a2G, hmeG, hs4G, ha2G, hmG⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hgLt : g.toNat < sEnd.toNat := by assumption
                    have hCtxG : DualCtxSound ps1.n.toNat thetaWs outG := by
                      have := hCtx; unfold DualCtxSound at this ⊢
                      rwa [← hmeG.1, ← hmeG.2.1, ← hmeG.2.2.1] at this
                    have hmAuxG : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
                        array64 (reqPtr + 32#64) betaWs ⋆
                        array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                        BwenDsOutMem (workPtr + 168#64) outG ⋆
                        DsAuxMem outG ⟨s4G, a2G, [], [], [], []⟩ ⋆
                        (array64 reqPtr reqHdr ⋆
                         array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                           bwenErrBadBuf] ⋆
                         array64 (workPtr + 400#64) tailW ⋆ Rtail)) mG := by
                      unfold DsAuxMem
                      rw [hmeG.2.2.2.1, hmeG.2.2.2.2.1, hmeG.2.2.2.2.2.1,
                          hmeG.2.2.2.2.2.2.2.2.1, hpS4, hpA2, hpCV1, hpScr]
                      simp only [↓reduceIte, sep_emp]; exact sep_cast hmG (by ac_rfl)
                    refine head_wp_call
                      (vs := (workPtr + 64#64, g, reqPtr + 32#64,
                        reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                      (hGrpEval (workPtr + 64#64, g, reqPtr + 32#64,
                        reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64,
                          ()) mG _ X ⟨ps1, pbuf, betaWs, thetaWs, outG,
                        ⟨s4G, a2G, [], [], [], []⟩, _, hmAuxG, hMeta, hCtxG, hbetaL,
                        by omega, hmeG.2.2.2.2.2.2.2.2.1.trans hpScr, hs4G, ha2G,
                        fun hne => absurd (hmeG.2.2.2.2.2.1.trans hpCV1) hne,
                        fun okG outG2 abG2 mG2 hmeG2 hs4G2 ha2G2 _ _ _ _ hmG2 hokG => ?_⟩)
                    have hmeG21 : DsOutMetaEq outG2 out1 := dsOutMetaEq_trans hmeG2 hmeG
                    have hmG2Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                        array64 (reqPtr + 32#64) betaWs ⋆
                        array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                          bwenErrBadBuf] ⋆
                        BwenDsOutMem (workPtr + 168#64) outG2 ⋆
                        array64 (workPtr + 336#64) abG2.s4Ws ⋆
                          array64 (workPtr + 368#64) abG2.a2Ws ⋆
                        array64 (workPtr + 400#64) tailW ⋆ Rtail) mG2 := by
                      unfold DsAuxMem at hmG2
                      rw [hmeG21.2.2.2.1, hmeG21.2.2.2.2.1, hmeG21.2.2.2.2.2.1,
                          hmeG21.2.2.2.2.2.2.2.2.1, hpS4, hpA2, hpCV1, hpScr] at hmG2
                      simp only [↓reduceIte, sep_emp] at hmG2; exact sep_cast hmG2 (by ac_rfl)
                    obtain ⟨Rg2, hRg2, hmG2U⟩ :
                        ∃ Rg2 : Mem 64 → Prop,
                          Rg2 = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                            array64 (reqPtr + 32#64) betaWs ⋆
                            array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                            array64 (workPtr + 336#64) abG2.s4Ws ⋆
                              array64 (workPtr + 368#64) abG2.a2Ws ⋆
                            array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                          (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                            bwenErrBadBuf] ⋆
                            array64 (workPtr + 168#64) [outG2.D_lo, outG2.P_hi, outG2.gap_hi,
                              outG2.rad_hi,
                              outG2.tmp_lo, outG2.tmp_hi, outG2.inv_1mc_hi, outG2.ct_hi,
                                outG2.eta_n,
                              outG2.partial_conj_hi, outG2.partial_reg_hi, outG2.pS4, outG2.pA2_4,
                              outG2.pCacheVlo, outG2.pCacheVhi, outG2.pCacheCn, outG2.pScreenOut,
                              outG2.screenBase, outG2.certified, outG2.screenedCount,
                                outG2.errCode] ⋆ Rg2) mG2 := by
                      refine ⟨_, rfl, ?_⟩
                      unfold BwenDsOutMem BwenDsOutStruct.toWords at hmG2Flat
                      exact sep_cast hmG2Flat (by ac_rfl)
                    cases okG
                    · clear hmG2Flat hmG2
                      sym =>
                        fsteps; tactic =>
                          rw [hRg2] at *
                          refine hRet0Req
                            [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, outG2.errCode]
                            outG2 abG2.s4Ws abG2.a2Ws tailW _ rfl hs4G2 ha2G2 htailL ?_
                          dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, ivPInfBits,
                            bwenErrBadBuf] at *
                          framecalc
                    obtain ⟨hColsStep, hGrpStep⟩ := hokG rfl
                    have hg1 := bv64_add1_toNat g (by omega)
                    clear hmG2
                    sym =>
                      fsteps_nogrp
                      fcall hAddHi; rename_i conjN hConjN
                      fsteps_nogrp
                      fcall hAddHi; rename_i regN hRegN
                      ftactic =>
                        clear hmG2U hRg2 Rg2
                        refine wp_step_grp0 (fun mF => mF = mG2) (fun Jnf hJnf =>
                          ?_) (fun _ mF hmF => by
                          subst hmF
                          obtain ⟨Rnf, hRnf, hmNf⟩ :
                              ∃ Rnf : Mem 64 → Prop,
                                Rnf = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                                  array64 (reqPtr + 32#64) betaWs ⋆
                                  array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                                  BwenDsOutMem (workPtr + 168#64) outG2 ⋆
                                  array64 (workPtr + 336#64) abG2.s4Ws ⋆
                                    array64 (workPtr + 368#64) abG2.a2Ws ⋆
                                  array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                                (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits,
                                  0#64, bwenErrBadBuf] ⋆ Rnf) mF :=
                            ⟨_, rfl, sep_cast hmG2Flat (by ac_rfl)⟩
                          clear hmG2Flat
                          sym => fsteps; tactic =>
                            rw [hRnf] at *
                            refine hRet0Req
                              [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                                bwenErrDualNonfin]
                              outG2 abG2.s4Ws abG2.a2Ws tailW _ rfl hs4G2 ha2G2 htailL ?_
                            dsimp only [ivPInfBits, bwenErrDualNonfin, bwenErrBadBuf] at *
                            framecalc)
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hg1]; omega
                          · tactic =>
                              have hcnF : f64IsFinite conjN = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hrnF : f64IsFinite regN = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              refine ⟨by rw [hg1]; omega, by rw [hg1]; omega, hcnF, hrnF,
                                fun gc hgc1 hgc2 j hj1 hj2 => ?_, fun P hVal => ?_,
                                outG2, abG2.s4Ws, abG2.a2Ws, hmeG21, hs4G2, ha2G2, hmG2Flat⟩
                              · rw [hg1] at hgc2
                                by_cases hlt : gc < g.toNat
                                · exact hColsG gc hgc1 hlt j hj1 hj2
                                · have heq : gc = g.toNat := by omega
                                  subst heq; exact hColsStep j hj1 hj2
                              · obtain ⟨_, _, haddC⟩ := hConjN hcnF
                                obtain ⟨_, _, haddR⟩ := hRegN hrnF
                                obtain ⟨_, _, ⟨cP, hcbP, hscP⟩, ⟨sP, hsNB, hsR⟩⟩ := hGrpCert P hVal
                                have hEffEq := psEffNg_eq_of_val hVal
                                have hgP : g.toNat < P.effNg := by omega
                                obtain ⟨_, _, hcbG, sG, hsGnn, hsGsq, hbpG⟩ := hGrpStep P hVal hgP
                                let cN : Fin P.effNg → Rat := fun k =>
                                  if k.val = g.toNat then f64ValRat outG2.partial_conj_hi else cP k
                                let sN : Fin P.effNg → Rat := fun k =>
                                  if k.val = g.toNat then sG else sP k
                                refine ⟨hcnF, hrnF, ⟨cN, fun k hk1 hk2 => ?_, ?_⟩,
                                  ⟨sN, fun k hk1 hk2 => ?_, ?_⟩⟩
                                · rw [hg1] at hk2; dsimp only [cN]
                                  by_cases heq : k.val = g.toNat
                                  · simp only [heq, ↓reduceIte]
                                    have hfin : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k :=
                                      Fin.ext heq.symm
                                    rw [← hfin]; exact hcbG
                                  · simp only [heq, ↓reduceIte]; exact hcbP k hk1 (by omega)
                                · rw [hg1]; dsimp only [cN]
                                  rw [rangeSum_update (p := P.effNg) (by omega) hgP cP _]; grind
                                · rw [hg1] at hk2; dsimp only [sN]
                                  by_cases heq : k.val = g.toNat
                                  · simp only [heq, ↓reduceIte]
                                    have hfin : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k :=
                                      Fin.ext heq.symm
                                    rw [← hfin]; exact ⟨hsGnn, hsGsq⟩
                                  · simp only [heq, ↓reduceIte]; exact hsNB k hk1 (by omega)
                                · rw [hg1, rangeSum_step (p := P.effNg) (by omega) hgP]
                                  have hcongr : rangeSum sStart.toNat g.toNat
                                      (fun k =>
                                        P.blockPen k (fun j =>
                                          f64ValRat (betaWs.getD j.val 0#64)) (sN k)) =
                                      rangeSum sStart.toNat g.toNat
                                      (fun k =>
                                        P.blockPen k (fun j =>
                                          f64ValRat (betaWs.getD j.val 0#64)) (sP k)) :=
                                    rangeSum_congr fun k _ hk2 => by
                                      dsimp only [sN]; simp [Nat.ne_of_lt hk2]
                                  rw [hcongr]; dsimp only [sN]; simp only [↓reduceIte]; grind
                          · tactic => exact rfl
                          · tactic => exact rfl
                · ftactic =>
                    have hgEq : g.toNat = sEnd.toNat := by omega
                    obtain ⟨Rexit, hRexit, hmExit⟩ :
                        ∃ Rexit : Mem 64 → Prop,
                          Rexit = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                            array64 (reqPtr + 32#64) betaWs ⋆
                            array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                            BwenDsOutMem (workPtr + 168#64) outG ⋆
                            array64 (workPtr + 336#64) s4G ⋆ array64 (workPtr + 368#64) a2G ⋆
                            array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                          (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                            bwenErrBadBuf] ⋆ Rexit) mG :=
                      ⟨_, rfl, sep_cast hmG (by ac_rfl)⟩
                    have hExitOk : ∀ mW : Mem 64,
                        (array64 workPtr [1#64, sStart, sEnd, modeFlag, totConj, totReg, 0#64,
                          bwenErrOk] ⋆ Rexit) mW →
                        Q (1#64, ()) mW := fun mW hmW => by
                      rw [hRexit] at hmW
                      let hdrOk : List (BitVec 64) :=
                        [1#64, sStart, sEnd, modeFlag, totConj, totReg, 0#64, bwenErrOk]
                      have hmGW : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
                          array64 workPtr hdrOk ⋆ BwenDsOutMem (workPtr + 168#64) outG ⋆
                          array64 (workPtr + 336#64) s4G ⋆ array64 (workPtr + 368#64) a2G ⋆
                          array64 (workPtr + 400#64) tailW ⋆ Rtail) mW := by
                        rw [hReqSplit]; exact sep_cast hmW (by dsimp only [hdrOk]; ac_rfl)
                      obtain ⟨wb', hl', htk64, hm'⟩ :=
                        hBackAll hdrOk outG s4G a2G tailW mW rfl hs4G ha2G htailL hmGW
                      exact hQ 1#64 wb' mW hl' (Or.inr rfl) hm' fun _ =>
                        ⟨pws, rws, hdrOk, probPtr, ps1, pbuf,
                         ⟨1#64, sStart, sEnd, modeFlag, totConj, totReg, 0#64, bwenErrOk⟩,
                         hpwsB, hrwsB, htk64.symm, rfl, hLay, hMeta, hrwsEq,
                         rfl, rfl, hs0, hs1, hfl, hsLt, htcF, htrF, hthetaEq ▸ hCtx.2.1,
                         Or.inr ⟨hMode0, hsEndNg,
                           fun gc h1 h2 => hbetaEq ▸ hColsG gc h1 (hgEq.symm ▸ h2),
                           fun P hVal => hbetaEq ▸ hthetaEq ▸ (hgEq ▸ hGrpCert P hVal)⟩⟩
                    clear hmG
                    sym => fsteps; tactic =>
                      refine hExitOk _ (by
                        dsimp only [ivPInfBits, bwenErrOk, bwenErrBadBuf] at *; framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        · tactic =>
            have h0 : ps1.nGroups = 0#64 := by assumption
            unfold psEffNg; simp [h0]
        · tactic =>
            have hne : ps1.nGroups ≠ 0#64 := by assumption
            have hneN : ps1.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
            have hF : (ps1.nGroups.toNat == 0) = false := beq_false_of_ne hneN
            unfold psEffNg; simp [hF]

/-! ## 3. Entry Slices (`dsWorkerOutInitSlice`, `dsWorkerEntrySlice`) &
`bwen_dual_shard_worker_bytes_wp` -/

private c0_subexpr_slice! dsWorkerOutInitSlice from bwen_dual_shard_worker_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF] cut [k at [to_group 1]]

private c0_subexpr_slice! dsWorkerEntrySlice from bwen_dual_shard_worker_bytes_body at [] cut
  [k at [to_jnz 3, jnzF,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
         to_jnz 5, jnzF]]

private c0_subexpr! dsWorkerPostParseSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group]

private theorem dsWorkerSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_dual_shard_worker_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      dsWorkerEntrySlice p0 p2 p3 p4 p5 (fun fixedSz =>
        dsWorkerOutInitSlice p4 (fun probOut outOut =>
          dsWorkerPostParseSub p0 p1 p2 p3 p4 p5 fixedSz probOut outOut)) := rfl

private theorem ds_worker_out_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {out0 : BwenDsOutStruct} {Rpre : Mem 64 → Prop} {m8 : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hm : (BwenDsOutMem (workPtr + 168#64) out0 ⋆ Rpre) m8)
    (hK : ∀ m2 : Mem 64,
      (BwenDsOutMem (workPtr + 168#64) { out0 with
        pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
        pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
        pScreenOut := 0#64, screenBase := 0#64,
        rad_hi := ivPInfBits, screenedCount := 0#64, errCode := bwenErrOk } ⋆ Rpre) m2 →
      wp Γ Q X (k (workPtr + 64#64) (workPtr + 168#64)) m2) :
    wp Γ Q X (dsWorkerOutInitSlice workPtr k) m8 := by
  unfold dsWorkerOutInitSlice
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    rad_hi := ivPInfBits, screenedCount := 0#64, errCode := bwenErrOk }
  obtain ⟨Rf, hRf, hmSp⟩ :
      ∃ Rf : Mem 64 → Prop,
        Rf = (array64 (workPtr + 200#64) [out0.tmp_lo, out0.tmp_hi, out0.inv_1mc_hi, out0.ct_hi,
          out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi] ⋆ Rpre) ∧
        (array64 (workPtr + 168#64) [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
         array64 (workPtr + 256#64) [out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi,
           out0.pCacheCn, out0.pScreenOut, out0.screenBase] ⋆
         array64 (workPtr + 312#64) [out0.certified, out0.screenedCount, out0.errCode] ⋆
           Rf) m8 := by
    refine ⟨_, rfl, ?_⟩
    rw [dsOutMem_split4] at hm
    have h1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
    have h2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
    have h3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
    rw [h1, h2, h3] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  have hLift : ∀ m2 : Mem 64,
      (array64 (workPtr + 168#64) [out0.D_lo, out0.P_hi, out0.gap_hi, ivPInfBits] ⋆
       array64 (workPtr + 256#64) [workPtr + 336#64, workPtr + 368#64, 0#64, 0#64, 0#64, 0#64,
         0#64] ⋆
       array64 (workPtr + 312#64) [out0.certified, 0#64, bwenErrOk] ⋆ Rf) m2 →
      (BwenDsOutMem (workPtr + 168#64) outInit ⋆ Rpre) m2 := fun m2 hmPost => by
    rw [hRf] at hmPost; rw [dsOutMem_split4]
    have h1 : workPtr + 168#64 + 32#64 = workPtr + 200#64 := by bv_omega
    have h2 : workPtr + 168#64 + 88#64 = workPtr + 256#64 := by bv_omega
    have h3 : workPtr + 168#64 + 144#64 = workPtr + 312#64 := by bv_omega
    rw [h1, h2, h3]; exact sep_cast hmPost (by dsimp only [outInit]; ac_rfl)
  sym =>
    fsteps_nogrp
    tactic =>
      refine hK _ (hLift _ ?_)
      dsimp only [ivPInfBits, bwenErrOk]; framecalc

private theorem ds_worker_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb ⋆ R) mem)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hrb60 : rb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenDsWorkerWitness pb rb wb') → Q (rc, ()) m')
    (hK : ∀ (rws wws : List (BitVec 64)) (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct)
        (s4_0 a2_0 tailW : List (BitVec 64)) (m8 : Mem 64),
        8 * wws.length = wb.length → 50 ≤ wws.length →
        8 * rws.length = rb.length → bytes64 rws = rb → 8 * rws.length ≤ 2 ^ 64 → 4 ≤ rws.length →
        s4_0.length = 4 → a2_0.length = 4 → tailW.length = wws.length - 50 →
        (BwenDsOutMem (workPtr + 168#64) out0 ⋆
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
           array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
           BwenProbMem (workPtr + 64#64) ps0 ⋆
           array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
           array64 (workPtr + 400#64) tailW ⋆ R)) m8 →
        wp Γ Q X (k 400#64) m8) :
    wp Γ Q X (dsWorkerEntrySlice probPtr reqPtr rlen workPtr wlen k) mem := by
  unfold dsWorkerEntrySlice
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  by_cases hw0 : workPtr = 0#64
  · subst hw0; sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  by_cases hw64 : wlen.toNat < 64
  · sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  by_cases hwal : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0 wb mem rfl hm
  have hwal : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Decidable.byContradiction hwal
  have hwMod8 : wb.length % 8 = 0 := by rw [← hwlen]; exact mod8_of_or_and7_ds workPtr wlen hwal
  obtain ⟨wws, hwwsL, hwwsB⟩ := GrindCheckers.Common.exists_words64 (wb.length / 8) wb (by omega)
  have h8wws : 8 * wws.length ≤ 2 ^ 64 := by omega
  have hwwsGe8 : 8 ≤ wws.length := by omega
  have hFailInit : ∀ (m' : Mem 64),
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
        array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' => by
    let wws' := [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ++ wws.drop 8
    refine hRet0 (bytes64 wws') m' (by rw [bytes64_length_ds]; simp [wws']; omega) ?_
    rw [← array64_eq_bytes workPtr wws' (by simp [wws']; omega),
      array64_append workPtr _ (wws.drop 8)]
    exact sep_cast hm' (by ac_rfl)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, Rw8, hRw8, hmW8⟩ :
      ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (Rw8 : Mem 64 → Prop),
        Rw8 = (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) ∧
        (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ Rw8) mem := by
    have htk8 : wws.take 8 = [wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
        wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64] := by
      match wws, hwwsGe8 with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
    refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
      wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, _, rfl, ?_⟩
    rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws, array64_split_at workPtr wws 8 hwwsGe8,
      htk8] at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, w1, w2, w3, w4, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic => framecalc) fun _ m1 hm1 => ?_
      clear hmW8; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, 0#64, w2, w3, w4, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic => framecalc) fun _ m2 hm2 => ?_
      clear hm1; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, 0#64, 0#64, w3, w4, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic => framecalc) fun _ m3 hm3 => ?_
      clear hm2; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, 0#64, 0#64, 0#64, w4, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic => framecalc) fun _ m4 hm4 => ?_
      clear hm3; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, w5, w6, w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivPInfBits] at *; framecalc) fun _ m5 hm5 => ?_
      clear hm4; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, w6,
        w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivPInfBits] at *; framecalc) fun _ m6 hm6 => ?_
      clear hm5; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
        w7] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivPInfBits] at *; framecalc) fun _ m7 hm7 => ?_
      clear hm6; sym => fsteps_nogrp; ftactic =>
      refine wp_step_grp0 (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
        bwenErrBadBuf] ⋆ Rw8)
        (fun _ _ => by sym => fsteps; tactic =>
          dsimp only [ivPInfBits, bwenErrBadBuf] at *; framecalc) fun _ m8 hm8 => ?_
      clear hm7
      have hFailPre : Q (0#64, ()) m8 := by
        rw [hRw8] at hm8; exact hFailInit m8 (sep_cast hm8 (by ac_rfl))
      by_cases hp0 : probPtr = 0#64
      · subst hp0; sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hr0 : reqPtr = 0#64
      · subst hr0; sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hr32 : rlen.toNat < 32
      · sym => fsteps_nogrp; tactic => exact hFailPre
      by_cases hral : ((reqPtr ||| rlen) &&& 7#64) ≠ 0#64
      · sym => fsteps_nogrp; tactic => exact hFailPre
      have hral : ((reqPtr ||| rlen) &&& 7#64) = 0#64 := Decidable.byContradiction hral
      by_cases hw400 : wlen.toNat < 400
      · sym => fsteps_nogrp; tactic => exact hFailPre
      have hrMod8 : rb.length % 8 = 0 := by rw [← hrlen]; exact mod8_of_or_and7_ds reqPtr rlen hral
      obtain ⟨rws, hrwsL, hrwsB⟩ :=
        GrindCheckers.Common.exists_words64 (rb.length / 8) rb (by omega)
      have h8rws : 8 * rws.length ≤ 2 ^ 64 := by omega
      have hrwsGe4 : 4 ≤ rws.length := by omega
      have hwwsGe50 : 50 ≤ wws.length := by omega
      obtain ⟨ps0, out0, s4_0, a2_0, tailW, hs4L0, ha2L0, htailL, hmFixed⟩ :
          ∃ (ps0 : BwenProbStruct) (out0 : BwenDsOutStruct) (s4_0 a2_0 tailW : List (BitVec 64)),
            s4_0.length = 4 ∧ a2_0.length = 4 ∧ tailW.length = wws.length - 50 ∧
            (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
              array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                bwenErrBadBuf] ⋆
              BwenProbMem (workPtr + 64#64) ps0 ⋆ BwenDsOutMem (workPtr + 168#64) out0 ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ R) m8 := by
        let wws1 : List (BitVec 64) :=
          [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ++ wws.drop 8
        have hwws1L : wws1.length = wws.length := by simp [wws1]; omega
        have hmArr : (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ array64 workPtr wws1 ⋆ R) m8 := by
          rw [hRw8] at hm8; rw [array64_append workPtr _ (wws.drop 8)]
          exact sep_cast hm8 (by ac_rfl)
        rw [work_ds_fixed_split workPtr wws1 (by omega)] at hmArr
        refine ⟨bwenProbOfListDs ((wws1.drop 8).take 13), bwenDsOutOfList ((wws1.drop 21).take 21),
          (wws1.drop 42).take 4, (wws1.drop 46).take 4, wws1.drop 50,
          by simp [hwws1L]; omega, by simp [hwws1L]; omega, by simp [hwws1L], ?_⟩
        have htk8 : wws1.take 8 =
          [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] := rfl
        rw [htk8] at hmArr; exact sep_cast hmArr (by ac_rfl)
      clear hm8 hFailPre hFailInit
      sym =>
        fsteps_nogrp
        tactic =>
          exact hK rws wws ps0 out0 s4_0 a2_0 tailW m8 (by omega) hwwsGe50
            (by omega) hrwsB h8rws hrwsGe4 hs4L0 ha2L0 htailL (sep_cast hmFixed (by ac_rfl))

private c0_subexpr! dsWorkerPostMetaSub from bwen_dual_shard_worker_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT]

private theorem ds_worker_post_meta_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr reqPtr rlen workPtr wlen : BitVec 64}
    {pb rb wb : List UInt8} {pws rws wws s4_0 a2_0 tailW : List (BitVec 64)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outInit : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hrlen : rlen.toNat = rb.length) (hwlen : wlen.toNat = wb.length)
    (hwb60 : wb.length < 2 ^ 60) (hwwsL : 8 * wws.length = wb.length) (hwwsGe50 : 50 ≤ wws.length)
    (hrwsL : 8 * rws.length = rb.length) (hrwsB : bytes64 rws = rb)
    (h8rws : 8 * rws.length ≤ 2 ^ 64) (hrwsGe4 : 4 ≤ rws.length)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4) (htailL : tailW.length = wws.length - 50)
    (hpS4_0 : outInit.pS4 = workPtr + 336#64) (hpA2_0 : outInit.pA2_4 = workPtr + 368#64)
    (hpCV1_0 : outInit.pCacheVlo = 0#64) (hpCV2_0 : outInit.pCacheVhi = 0#64)
    (hpCN_0 : outInit.pCacheCn = 0#64) (hpScr_0 : outInit.pScreenOut = 0#64)
    (hpwsB : bytes64 pws = pb) (hLay : ParsedProbLayout probPtr pws ps1 pbuf)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsWorkerWitness pb rb wb') → Q (rc, ()) m')
    (hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
        (bytes reqPtr rb ⋆
         array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3) :
    wp Γ Q X (dsWorkerPostMetaSub reqPtr rlen workPtr wlen 400#64 (workPtr + 64#64) (workPtr +
      168#64)) m3 := by
  unfold dsWorkerPostMetaSub
  have hnM := hMeta.2.1; have hpM := hMeta.2.2.2.1
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hm3U := hm3Prob
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm3U
  sym =>
    fsteps_nogrp
    · tactic =>
        obtain ⟨wb', hlen', _, hm'⟩ := hBackAll
          [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
          outInit s4_0 a2_0 tailW m3 rfl hs4L0 ha2L0 htailL (sep_cast hm3Prob (by ac_rfl))
        exact hRet0 wb' m3 hlen' hm'
    · ftactic =>
        have hrlenEq : rlen = 32#64 + (ps1.p + ps1.n) * 8#64 := by assumption
        have hrwsEq : rws.length = 4 + ps1.p.toNat + ps1.n.toNat := by
          have h1 := congrArg BitVec.toNat hrlenEq
          have hpn : (ps1.p + ps1.n).toNat = ps1.p.toNat + ps1.n.toNat :=
            bv64_add_toNat ps1.p ps1.n (by omega)
          have hmul : ((ps1.p + ps1.n) * 8#64).toNat = (ps1.p.toNat + ps1.n.toNat) * 8 := by
            rw [BitVec.toNat_mul, hpn, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
          have hadd : (32#64 + (ps1.p + ps1.n) * 8#64).toNat = 32 +
            (ps1.p.toNat + ps1.n.toNat) * 8 := by
            rw [BitVec.toNat_add, hmul, show (32#64).toNat = 32 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [hadd] at h1; omega
        let reqHdr := [rws.getD 0 0#64, rws.getD 1 0#64, rws.getD 2 0#64, rws.getD 3 0#64]
        let betaWs := (rws.drop 4).take ps1.p.toNat
        let thetaWs := (rws.drop (4 + ps1.p.toNat)).take ps1.n.toNat
        have hbetaL : betaWs.length = ps1.p.toNat := by simp [betaWs]; omega
        have hthetaL : thetaWs.length = ps1.n.toNat := by simp [thetaWs]; omega
        have hReqSplit : bytes reqPtr rb =
            (array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
             array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs) := by
          rw [← hrwsB, ← array64_eq_bytes reqPtr rws h8rws,
            array64_split_at reqPtr rws 4 hrwsGe4,
            array64_split_at _ (rws.drop 4) ps1.p.toNat (by simp; omega)]
          have htk4 : rws.take 4 = reqHdr := by
            dsimp only [reqHdr]
            match rws, hrwsGe4 with | _ :: _ :: _ :: _ :: _, _ => rfl
          have hdr : (rws.drop 4).drop ps1.p.toNat = thetaWs := by
            rw [List.drop_drop]; dsimp only [thetaWs]
            rw [List.take_of_length_le (by simp; omega)]
          have haddr : reqPtr + BitVec.ofNat 64 (8 * 4) + BitVec.ofNat 64 (8 * ps1.p.toNat) =
              reqPtr + 32#64 + ps1.p * 8#64 :=
            (addr_mul8 (reqPtr + 32#64) ps1.p ps1.p.toNat rfl).symm
          rw [htk4, hdr, haddr, show reqPtr + BitVec.ofNat 64 (8 * 4) = reqPtr + 32#64 from rfl]
          ac_rfl
        have hmReq : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
            array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
            array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
            BwenDsOutMem (workPtr + 168#64) outInit ⋆
            array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
            array64 (workPtr + 400#64) tailW ⋆ Rtail) m3 := by
          rw [hReqSplit] at hm3Prob; exact sep_cast hm3Prob (by ac_rfl)
        have hRet0Req : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
            (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
            hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
            (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
              array64 (reqPtr + 32#64) betaWs ⋆
              array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
              array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
              array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
              array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
            Q (0#64, ()) m' := fun hdr out' s4' a2' tail' m' hh hs ha ht hm' => by
          have h1 : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
              array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
              array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
              array64 (workPtr + 400#64) tail' ⋆ Rtail) m' := by
            rw [hReqSplit]; exact sep_cast hm' (by ac_rfl)
          obtain ⟨wb', hl', _, hm''⟩ := hBackAll hdr out' s4' a2' tail' m' hh hs ha ht h1
          exact hRet0 wb' m' hl' hm''
        clear hm3U hm3Prob
        dsimp only [reqHdr] at hmReq
        sym =>
          fsteps_nogrp
          · tactic =>
              exact hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
                outInit s4_0 a2_0 tailW m3 rfl hs4L0 ha2L0 htailL hmReq
          · tactic =>
              exact hRet0Req [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf]
                outInit s4_0 a2_0 tailW m3 rfl hs4L0 ha2L0 htailL hmReq
          · ftactic =>
              let sStart := rws.getD 0 0#64
              let sEnd := rws.getD 1 0#64
              let flags := rws.getD 2 0#64
              let radHi := rws.getD 3 0#64
              let modeFlag := flags &&& 1#64
              have hsLt : sStart.toNat < sEnd.toNat := by
                dsimp only [sStart, sEnd]; bv_omega
              let Rset : Mem 64 → Prop :=
                array64 reqPtr reqHdr ⋆ array64 (reqPtr + 32#64) betaWs ⋆
                array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                  bwenErrBadBuf] ⋆
                array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                array64 (workPtr + 400#64) tailW ⋆ Rtail
              refine head_wp_call
                (vs := (workPtr + 64#64, reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                (hSetup (workPtr + 64#64, reqPtr + 32#64 + ps1.p * 8#64, workPtr + 168#64,
                  ()) m3 _ X
                  ⟨ps1, pbuf, thetaWs, outInit, Rset, sep_cast hmReq (by dsimp only [Rset]; ac_rfl),
                   hMeta, hthetaL, fun okS out1 m4 hpS4 hpA2 hpCV1 hpCV2 hpCN hpScr hsb hm4 hokS =>
                     ?_⟩)
              have hm4Flat : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                  array64 (reqPtr + 32#64) betaWs ⋆
                  array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                  array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                    bwenErrBadBuf] ⋆
                  BwenDsOutMem (workPtr + 168#64) out1 ⋆
                  array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                  array64 (workPtr + 400#64) tailW ⋆ Rtail) m4 :=
                sep_cast hm4 (by dsimp only [Rset]; ac_rfl)
              cases okS
              · obtain ⟨Rsf, hRsf, hmSf⟩ :
                    ∃ Rsf : Mem 64 → Prop,
                      Rsf = (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 reqPtr reqHdr ⋆
                        array64 (reqPtr + 32#64) betaWs ⋆
                        array64 (reqPtr + 32#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
                        array64 (workPtr + 400#64) tailW ⋆ Rtail) ∧
                      (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                        bwenErrBadBuf] ⋆
                        array64 (workPtr + 168#64) [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
                          out1.tmp_lo, out1.tmp_hi, out1.inv_1mc_hi, out1.ct_hi, out1.eta_n,
                          out1.partial_conj_hi, out1.partial_reg_hi, out1.pS4, out1.pA2_4,
                          out1.pCacheVlo, out1.pCacheVhi, out1.pCacheCn, out1.pScreenOut,
                          out1.screenBase, out1.certified, out1.screenedCount, out1.errCode] ⋆
                            Rsf) m4 := by
                  refine ⟨_, rfl, ?_⟩
                  unfold BwenDsOutMem BwenDsOutStruct.toWords at hm4Flat
                  exact sep_cast hm4Flat (by ac_rfl)
                clear hm4 hm4Flat
                sym =>
                  fsteps; tactic =>
                    rw [hRsf] at *
                    refine hRet0Req
                      [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, out1.errCode]
                      out1 s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
                    dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, ivPInfBits,
                      bwenErrBadBuf] at *; framecalc
              have hCtx := hokS rfl
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hMode1 : modeFlag = 1#64 := by assumption
                    fsplit_wp (ds_worker_col_mode_wp hBwenSlice hwlen hwwsL hwb60 hwwsGe50
                      hpwsB hrwsB hLay hMeta hrwsEq rfl rfl hbetaL hs4L0 ha2L0 htailL
                      rfl rfl rfl hMode1 hsLt hCtx (hpS4.trans hpS4_0) (hpA2.trans hpA2_0)
                      (hpCV1.trans hpCV1_0) (hpCV2.trans hpCV2_0) (hpCN.trans hpCN_0)
                        (hpScr.trans hpScr_0)
                      hReqSplit hBackAll hRet0Req hQ hm4Flat)
                · ftactic =>
                    have hMode0 : modeFlag = 0#64 := by
                      have hne : modeFlag ≠ 1#64 := by assumption
                      have hlt : modeFlag.toNat < 2 := by
                        dsimp only [modeFlag]
                        rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl,
                            show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
                        omega
                      apply BitVec.eq_of_toNat_eq
                      have hne1 : modeFlag.toNat ≠ 1 := fun h => hne (BitVec.eq_of_toNat_eq h)
                      rw [show (0#64).toNat = 0 from rfl]; omega
                    fsplit_wp (ds_worker_grp_mode_wp hAddHi hGrpEval
                      hpwsB hrwsB hLay hMeta hrwsEq rfl rfl hbetaL hs4L0 ha2L0 htailL
                      rfl rfl rfl hMode0 hsLt hCtx (hpS4.trans hpS4_0) (hpA2.trans hpA2_0)
                      (hpCV1.trans hpCV1_0) (hpScr.trans hpScr_0)
                      hReqSplit hBackAll hRet0Req hQ hm4Flat)

public theorem bwen_dual_shard_worker_bytes_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hParse : Γ.Has "bwen_ds_parse_prob_bytes" bwenParseProbBytesSpec)
    (hValMeta : Γ.Has "bwen_ds_validate_meta" bwenDsValidateMetaSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec) :
    ∀ xs m Q X, bwenDualShardWorkerBytesSpec xs m Q X →
      Func.wp Γ bwen_dual_shard_worker_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, reqPtr, rlen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, rb, wb, R, hm, hplen, hrlen, hwlen, hpb60, hrb60, hwb60, hQ⟩
  refine func_wp_eq (dsWorkerSplit_eq probPtr plen reqPtr rlen workPtr wlen) ?_
  refine ds_worker_entry_slice_wp hm hrlen hwlen hrb60 hwb60 hQ ?_
  intro rws wws ps0 out0 s4_0 a2_0 tailW m8 hwwsL hwwsGe50 hrwsL hrwsB h8rws hrwsGe4
    hs4L0 ha2L0 htailL hm8Fixed
  refine ds_worker_out_init_wp hm8Fixed ?_
  intro m2 hm2Out
  unfold dsWorkerPostParseSub
  let outInit : BwenDsOutStruct := { out0 with
    pS4 := workPtr + 336#64, pA2_4 := workPtr + 368#64,
    pCacheVlo := 0#64, pCacheVhi := 0#64, pCacheCn := 0#64,
    pScreenOut := 0#64, screenBase := 0#64,
    rad_hi := ivPInfBits, screenedCount := 0#64, errCode := bwenErrOk }
  have hpS4_0 : outInit.pS4 = workPtr + 336#64 := rfl
  have hpA2_0 : outInit.pA2_4 = workPtr + 368#64 := rfl
  have hpCV1_0 : outInit.pCacheVlo = 0#64 := rfl
  have hpCV2_0 : outInit.pCacheVhi = 0#64 := rfl
  have hpCN_0 : outInit.pCacheCn = 0#64 := rfl
  have hpScr_0 : outInit.pScreenOut = 0#64 := rfl
  have hmParse : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps0 ⋆
      (bytes reqPtr rb ⋆
       array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ R)) m2 := sep_cast hm2Out (by ac_rfl)
  have hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb' m' hl hm' => hQ 0#64 wb' m' hl (Or.inl rfl) hm' (fun h => by cases h)
  have hJoinFixed : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
        array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr ps' out' s4' a2' tail' m' hh hs ha ht hm'
    let wws' := hdr ++ ps'.toWords ++ out'.toWords ++ s4' ++ a2' ++ tail'
    have hlen' : wws'.length = wws.length := by
      simp [wws', hh, hs, ha, ht, BwenProbStruct.toWords, BwenDsOutStruct.toWords]; omega
    refine ⟨bytes64 wws', by rw [bytes64_length_ds, hlen']; omega, ?_, ?_⟩
    · have hba : ∀ a b : List (BitVec 64), bytes64 (a ++ b) = bytes64 a ++ bytes64 b := fun a b =>
        by
        unfold bytes64; exact List.flatMap_append
      have htk : wws'.take 8 = hdr := by
        simp only [wws', List.append_assoc,
          List.take_append_of_le_length (by omega : 8 ≤ hdr.length),
          List.take_of_length_le (by omega : hdr.length ≤ 8)]
      rw [← List.take_append_drop 8 wws', hba,
        List.take_append_of_le_length (by rw [bytes64_length_ds, List.length_take]; omega),
        htk, List.take_of_length_le (by rw [bytes64_length_ds, hh]; decide)]
    · rw [← array64_eq_bytes workPtr wws' (by omega)]
      have hj := work_ds_fixed_join workPtr hdr s4' a2' tail' ps' out' hh hs ha
      rw [← hj]; exact sep_cast hm' (by ac_rfl)
  have hJoinRet0 : ∀ (hdr : List (BitVec 64)) (ps' : BwenProbStruct) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
        array64 workPtr hdr ⋆ BwenProbMem (workPtr + 64#64) ps' ⋆
        BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' →
      Q (0#64, ()) m' := fun hdr ps' out' s4' a2' tail' m' hh hs ha ht hm' => by
    obtain ⟨wb', hlen', _, hm''⟩ := hJoinFixed hdr ps' out' s4' a2' tail' m' hh hs ha ht hm'
    exact hRet0 wb' m' hlen' hm''
  refine wp_step_grp0
    (fun mF => ∃ psF : BwenProbStruct,
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆
        array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
        BwenProbMem (workPtr + 64#64) psF ⋆ BwenDsOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) tailW ⋆ R) mF)
    (fun Jbad hJbad => ?_)
    (fun _ mF ⟨psF, hmF⟩ => by
      obtain ⟨Rbad, hRbad, hmBad⟩ :
          ∃ Rbad : Mem 64 → Prop,
            Rbad = (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ BwenProbMem (workPtr + 64#64) psF ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆ R) ∧
            (array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
              Rbad) mF :=
        ⟨_, rfl, sep_cast hmF (by ac_rfl)⟩
      clear hmF
      sym => fsteps; tactic =>
        rw [hRbad] at *
        refine hJoinRet0
          [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadProb]
          psF outInit s4_0 a2_0 tailW _ rfl hs4L0 ha2L0 htailL ?_
        dsimp only [ivNInfBits, ivPInfBits, bwenErrBadProb, bwenErrBadBuf] at *; framecalc)
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m2 _ X ⟨pb, ps0, _, hmParse, hplen, hpb60,
      fun okP ps1 m3 hm3 _ hokP => ?_⟩)
  cases okP
  · sym => fsteps_nogrp; tactic => exact ⟨ps1, sep_cast hm3 (by ac_rfl)⟩
  obtain ⟨_, _, pws, pbuf, _, hpwsB, hLay, _, _⟩ := hokP rfl
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLay
  have hBufLens := ds_parsedProbLayout_buf_lens hLay
  let Rtail : Mem 64 → Prop := Rtail0 ⋆ R
  have hm3Prob : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆
      (bytes reqPtr rb ⋆
       array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
       BwenDsOutMem (workPtr + 168#64) outInit ⋆
       array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
       array64 (workPtr + 400#64) tailW ⋆ Rtail)) m3 := by
    have h1 : ((bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ emp) ⋆
        (bytes reqPtr rb ⋆
         array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64, bwenErrBadBuf] ⋆
         BwenDsOutMem (workPtr + 168#64) outInit ⋆
         array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
         array64 (workPtr + 400#64) tailW ⋆ R)) m3 := by
      rw [hpwsB, sep_emp]; exact sep_cast hm3 (by ac_rfl)
    exact sep_cast (sep_mono hToProb0 h1) (by dsimp only [Rtail]; ac_rfl)
  have hFromProb : ∀ (F : Mem 64 → Prop) (m' : Mem 64),
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0 ⋆ F) m' →
      (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) ps1 ⋆ F) m' := fun F m' hm' => by
    have h0 : ((ProbMem (workPtr + 64#64) ps1 pbuf ⋆ Rtail0) ⋆ F) m' := sep_cast hm' (by ac_rfl)
    have h1 := sep_mono hFromProb0 h0
    rw [hpwsB, sep_emp] at h1; exact sep_cast h1 (by ac_rfl)
  have hBackAll : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
      (s4' a2' tail' : List (BitVec 64)) (m' : Mem 64),
      hdr.length = 8 → s4'.length = 4 → a2'.length = 4 → tail'.length = wws.length - 50 →
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ bytes reqPtr rb ⋆
        array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ Rtail) m' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' := by
    intro hdr out' s4' a2' tail' m' hh hs ha ht hm'
    have h1 :=
      hFromProb (bytes reqPtr rb ⋆ array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
        array64 (workPtr + 400#64) tail' ⋆ R) m' (sep_cast hm' (by dsimp only [Rtail]; ac_rfl))
    exact hJoinFixed hdr ps1 out' s4' a2' tail' m' hh hs ha ht (sep_cast h1 (by ac_rfl))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
        (hValMeta (workPtr + 64#64, ()) m3 _ X ⟨fun h => absurd h (by bv_omega), fun _ =>
          ⟨ps1, pbuf, _, hm3Prob, fun _ _ => hBufLens, fun okM hokM => ?_⟩⟩)
      cases okM
      · sym => fsteps_nogrp; tactic =>
          have h1 := hFromProb (bytes reqPtr rb ⋆
              array64 workPtr [0#64, 0#64, 0#64, 0#64, ivPInfBits, ivPInfBits, 0#64,
                bwenErrBadBuf] ⋆
              BwenDsOutMem (workPtr + 168#64) outInit ⋆
              array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
              array64 (workPtr + 400#64) tailW ⋆
                R) m3 (sep_cast hm3Prob (by dsimp only [Rtail]; ac_rfl))
          exact ⟨ps1, sep_cast h1 (by ac_rfl)⟩
      have hMeta := hokM rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          fsplit_wp (ds_worker_post_meta_wp hAddHi hSetup hBwenSlice hGrpEval
            hrlen hwlen hwb60 hwwsL hwwsGe50 hrwsL hrwsB h8rws hrwsGe4
            hs4L0 ha2L0 htailL hpS4_0 hpA2_0 hpCV1_0 hpCV2_0 hpCN_0 hpScr_0
            hpwsB hLay hMeta hRet0 hBackAll hQ hm3Prob)
#assert_std3 bwen_dual_shard_worker_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
