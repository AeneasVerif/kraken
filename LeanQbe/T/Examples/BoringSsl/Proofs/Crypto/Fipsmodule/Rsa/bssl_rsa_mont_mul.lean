/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_rsa_mont_mul`

Proves `bssl_rsa_mont_mul_wp` against `bsslRsaMontMulSpec`: composes `rsa_cios_mul_add`,
`rsa_cios_reduce_step`, `bssl_rsa_limbs_ge`, and `bssl_rsa_limbs_sub_raw` over stack
`u64 t[66]` (`528` B), supporting arbitrary aliasing between `out`, `a`, and `b`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

private theorem ciosMulAdd_length (t b : List UInt64) (ai : UInt64) (ht : t.length = b.length + 2) :
    (ciosMulAdd t b ai).length = b.length + 2 := by
  have hloop : ∀ (ts bs : List UInt64) (a c : UInt64),
      ts.length = bs.length → (ciosMulAddLoop ts bs a c).1.length = ts.length := by
    intro ts; induction ts with
    | nil => intro bs _ _ h; cases bs with | nil => rfl | cons _ _ => simp at h
    | cons _ ts ih =>
      intro bs a c h; cases bs with
      | nil => simp at h
      | cons _ bs =>
        simp only [ciosMulAddLoop, List.length_cons]
        exact congrArg Nat.succ (ih bs a _ (by simpa using h))
  dsimp only [ciosMulAdd]
  rw [List.length_append, hloop _ _ _ _ (by rw [List.length_take_of_le (by omega)]),
    List.length_take_of_le (by omega)]
  rfl

private theorem ciosReduceStep_length (t n : List UInt64) (n0 : UInt64)
    (hn : 0 < n.length) (ht : t.length = n.length + 2) :
    (ciosReduceStep t n n0).length = n.length + 2 := by
  have hloop : ∀ (ts ns : List UInt64) (m c : UInt64),
      ts.length = ns.length → (ciosRedLoop ts ns m c).1.length = ts.length := by
    intro ts; induction ts with
    | nil => intro ns _ _ h; cases ns with | nil => rfl | cons _ _ => simp at h
    | cons _ ts ih =>
      intro ns m c h; cases ns with
      | nil => simp at h
      | cons _ ns =>
        simp only [ciosRedLoop, List.length_cons]
        exact congrArg Nat.succ (ih ns m _ (by simpa using h))
  dsimp only [ciosReduceStep]
  have htl : ((t.drop 1).take (n.length - 1)).length = (n.drop 1).length := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega), List.length_drop]
  rw [List.length_append, hloop _ _ _ _ htl,
    List.length_take_of_le (by rw [List.length_drop]; omega)]
  simp; omega

private theorem montMulLoop_length (b n : List UInt64) (n0 : UInt64)
    (hb : b.length = n.length) (hn : 0 < n.length) :
    ∀ (a t : List UInt64), t.length = n.length + 2 →
      (montMulLoop b n n0 a t).length = n.length + 2
  | [], _, ht => ht
  | ai :: rest, t, ht =>
    montMulLoop_length b n n0 hb hn rest _
      (ciosReduceStep_length _ n n0 hn (hb ▸ ciosMulAdd_length t b ai (hb.symm ▸ ht)))

private theorem montMulLoop_snoc (b n : List UInt64) (n0 : UInt64) :
    ∀ (a : List UInt64) (ai : UInt64) (t : List UInt64),
      montMulLoop b n n0 (a ++ [ai]) t =
        ciosReduceStep (ciosMulAdd (montMulLoop b n n0 a t) b ai) n n0
  | [], _, _ => rfl
  | _ :: rest, ai, _ => montMulLoop_snoc b n n0 rest ai _

private theorem montMulLoop_take_succ (b n a : List UInt64) (n0 : UInt64) (t0 : List UInt64)
    (i : Nat) (hi : i < a.length) :
    montMulLoop b n n0 (a.take (i + 1)) t0 =
      ciosReduceStep (ciosMulAdd (montMulLoop b n n0 (a.take i) t0) b (a[i]'hi)) n n0 := by
  rw [List.take_succ_eq_append_getElem hi]
  exact montMulLoop_snoc b n n0 (a.take i) (a[i]'hi) t0

private theorem frameLimbs_of_eq_sep {m : Mem 64} {p : BitVec 64} {xs : List (BitVec 64)}
    {P R : Mem 64 → Prop} (hm : (P ⋆ R) m) (hr : FrameLimbs64Readable R p xs) :
    FrameLimbs64Readable (Eq m) p xs := by
  intro mr hmr; subst hmr
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, _, hR⟩
  obtain ⟨R', hm2⟩ := hr m2 hR
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (array64 p xs ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
    fperm h1⟩

private theorem frameLimbs_of_sep_right {p : BitVec 64} {xs : List (BitVec 64)}
    {P R : Mem 64 → Prop} (hr : FrameLimbs64Readable R p xs) :
    FrameLimbs64Readable (P ⋆ R) p xs := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, _, hR⟩
  obtain ⟨R', hm2⟩ := hr m2 hR
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (array64 p xs ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
    fperm h1⟩

private theorem limbsReadable_of_sep_right {m : Mem 64} {p : BitVec 64} {xs : List (BitVec 64)}
    {P R : Mem 64 → Prop} (hm : (P ⋆ R) m) (hr : FrameLimbs64Readable R p xs) :
    Limbs64Readable m p xs :=
  frameLimbs_of_sep_right hr m hm

private theorem frameLimbs_of_readable_eq {m : Mem 64} {p : BitVec 64} {xs : List (BitVec 64)}
    (hr : Limbs64Readable m p xs) : FrameLimbs64Readable (Eq m) p xs := by
  intro mr hmr; subst hmr; exact hr

private theorem limbsReadable_of_sep_eq_m {m m' : Mem 64} {P : Mem 64 → Prop}
    {p : BitVec 64} {xs : List (BitVec 64)}
    (h : (P ⋆ Eq m) m') (hr : Limbs64Readable m p xs) : Limbs64Readable m' p xs := by
  rcases sep_iff.mp h with ⟨m1, _, hu, hd, _, rfl⟩
  obtain ⟨R', hm'⟩ := hr
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (array64 p xs ⋆ R')) m' := sep_iff.mpr ⟨m1, m, hu, hd, rfl, hm'⟩
    fperm h1⟩

private theorem reclaim_t66_out {tPtr : BitVec 64} {tLow tTail : List (BitVec 64)}
    {k2 : Nat} {P R : Mem 64 → Prop} {m' : Mem 64}
    (htL : tLow.length = k2) (hL : k2 + tTail.length = 66)
    (h : (P ⋆ (array64 tPtr tLow ⋆ array64 (tPtr + BitVec.ofNat 64 (8 * k2)) tTail ⋆ R)) m') :
    ∃ mOut, (Eq mOut ⋆ region tPtr 528) m' ∧ (P ⋆ R) mOut := by
  subst htL
  have h1 : (array64 tPtr (tLow ++ tTail) ⋆ (P ⋆ R)) m' := by
    rw [array64_append]; fperm h
  have h2 := array64_to_region (tLow ++ tTail) tPtr (P ⋆ R) m' (by simp [hL]) h1
  rw [List.length_append, hL] at h2
  have h3 : ((P ⋆ R) ⋆ region tPtr 528) m' := by fperm h2
  rcases sep_iff.mp h3 with ⟨mOut, mT, hu, hd, hPR, hreg⟩
  exact ⟨mOut, sep_iff.mpr ⟨mOut, mT, hu, hd, rfl, hreg⟩, hPR⟩

private theorem mont_mul_copy_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q' : Post []} {X' : XPost} {Jdone : Cont []}
    {outPtr tPtr k : BitVec 64} {tLowBv initOut : List (BitVec 64)} {Rtail : Mem 64 → Prop}
    {m0 : Mem 64}
    (hkLt61 : k.toNat < 2 ^ 61) (hkLt64 : k.toNat < 2 ^ 64)
    (htLowL : tLowBv.length = k.toNat) (hioL : initOut.length = k.toNat)
    (hm0 : (array64 outPtr initOut ⋆ Rtail) m0)
    (hrT : FrameLimbs64Readable Rtail tPtr tLowBv)
    (hExit : ∀ mEnd, (array64 outPtr tLowBv ⋆ Rtail) mEnd → Jdone () mEnd) :
    wpRoInd ro Γ Ψ Q' X'
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var p.1, Arg.var k, ()) } fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ { code := .mul i64, args := (Arg.var p.1, Arg.imm (8 : BitVec 64), ()) }
              fun p2 =>
             .let_ { code := .add i64, args := (Arg.var outPtr, Arg.var p2.1, ()) } fun p3 =>
             .let_ { code := .mul i64, args := (Arg.var p.1, Arg.imm (8 : BitVec 64), ()) }
              fun p4 =>
             .let_ { code := .add i64, args := (Arg.var tPtr, Arg.var p4.1, ()) } fun p5 =>
             .load i64 (Arg.var p5.1) fun ld =>
             .store (Arg.var ld) (Arg.var p3.1)
               (.let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun p6 =>
                .let_ { code := .add i64, args := (Arg.var p.1, Arg.var p6.1, ()) } fun p7 =>
                .jump Js.1 (Arg.var p7.1, ())))
            (.jump Jdone ())) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), ()))) m0 := by
  let Inv3 : Tup Val [i64] → Mem 64 → Prop := fun (j, ()) m3l =>
    j.toNat ≤ k.toNat ∧
    (array64 outPtr (tLowBv.take j.toNat ++ initOut.drop j.toNat) ⋆ Rtail) m3l
  refine rsa_wpRoInd_loop_inv Inv3 (fun (j, ()) _ => k.toNat - j.toNat)
    (fun J3 hJ3 => hJ3 (0#64, ()) m0 ⟨Nat.zero_le _, by simpa using hm0⟩)
    (fun J3 (j, ()) m3l ⟨hjle, hm3l⟩ ih3 => ?_)
  by_cases hlt3 : j.toNat < k.toNat
  · let curO := tLowBv.take j.toNat ++ initOut.drop j.toNat
    have hpref : (tLowBv.take j.toNat).length = j.toNat :=
      List.length_take_of_le (htLowL ▸ Nat.le_of_lt hlt3)
    have hcurOL : curO.length = k.toNat := by
      simp only [curO, List.length_append, hpref, List.length_drop, hioL]
      exact Nat.add_sub_of_le (Nat.le_of_lt hlt3)
    have hmulJ : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) :=
      bv64_mul8_eq_ofNat j (Nat.lt_trans hlt3 hkLt61)
    have hjLow : j.toNat < tLowBv.length := htLowL ▸ hlt3
    let vj := tLowBv[j.toNat]'hjLow
    have hldTj : loadVal (roLoadMem ro.mem m3l) i64 (tPtr + j * 8#64) = some vj := by
      rw [hmulJ]; exact load_u64_frame_ro j.toNat hjLow hm3l hrT
    obtain ⟨_, hm3l'⟩ := store_u64_array64 j.toNat (hcurOL ▸ hlt3) vj hm3l
    have hm3l'' : (array64 outPtr (curO.set j.toNat vj) ⋆ Rtail)
        (Mem.storeInt m3l (outPtr + j * 8#64) 8 vj.toInt) := by
      have hstEq : storeMem m3l i64 (outPtr + BitVec.ofNat 64 (8 * j.toNat)) vj =
          Mem.storeInt m3l (outPtr + j * 8#64) 8 vj.toInt := by
        rw [← hmulJ]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]
        rw [BitVec.setWidth_eq]
      rwa [hstEq] at hm3l'
    have hcurSet : curO.set j.toNat vj =
        tLowBv.take (j.toNat + 1) ++ initOut.drop (j.toNat + 1) := by
      dsimp only [curO]
      rw [List.take_succ_eq_append_getElem hjLow,
        List.set_append_right _ _ (Nat.le_of_eq hpref), hpref,
        Nat.sub_self, List.drop_eq_getElem_cons (hioL ▸ hlt3),
        List.set_cons_zero, List.append_assoc, List.singleton_append]
    have hj1 : (j + BitVec.signExtend 64 (1 : BitVec 32)).toNat = j.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt3 hkLt64)]
    have hdec3 : k.toNat - (j + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        k.toNat - j.toNat := by rw [hj1]; exact Nat.sub_succ_lt_self k.toNat j.toNat hlt3
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      refine ⟨vj, hldTj, ?_⟩
      sym =>
        fsteps_nogrp
        tactic => exact hdec3
        tactic => exact ⟨by rw [hj1]; exact hlt3, by rw [hj1, ← hcurSet]; exact hm3l''⟩
  · have hjEq : j.toNat = k.toNat := Nat.le_antisymm hjle (Nat.not_lt.mp hlt3)
    rw [hjEq, ← htLowL, List.take_length, htLowL, ← hioL, List.drop_length,
      List.append_nil] at hm3l
    have hfin := hExit m3l hm3l
    clear hm3l hm0
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hfin

/-- FrameCalc V2.9 WP proof for `bssl_rsa_mont_mul`. -/
public theorem bssl_rsa_mont_mul_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMulAdd : Γ.Has "rsa_cios_mul_add" rsaCiosMulAddSpec)
    (hRed : Γ.Has "rsa_cios_reduce_step" rsaCiosReduceStepSpec)
    (hGe : Γ.Has "bssl_rsa_limbs_ge" bsslRsaLimbsGeSpec)
    (hSub : Γ.Has "bssl_rsa_limbs_sub_raw" bsslRsaLimbsSubRawSpec) :
    ∀ a m Q X, bsslRsaMontMulSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_mont_mul_body a m Q X := by
  rintro ⟨outPtr, aPtr, bPtr, nPtr, n0, k, ⟨⟩⟩ m Q X
    ⟨hkPos, hkLe, aLimbs, bLimbs, nLimbs, R, haL, hbL, hnL, hrA, hrB, hmOut, hrN, hQ⟩
  unfold Func.wpRoInd bssl_rsa_mont_mul_body
  have hmax64 : rsaMaxLimbs = 64 := rfl
  have hkLe64 : k.toNat ≤ 64 := hkLe
  have hkLt61 : k.toNat < 2 ^ 61 := by omega
  have hk8Le : 8 * k.toNat ≤ 2 ^ 64 := by omega
  have hkLt64 : k.toNat < 2 ^ 64 := by omega
  let aU := bvLimbsToU64 aLimbs
  let bU := bvLimbsToU64 bLimbs
  let nU := bvLimbsToU64 nLimbs
  let n0U := UInt64.ofBitVec n0
  have haUL : aU.length = k.toNat := by simp [aU, bvLimbsToU64_length, haL]
  have hbUL : bU.length = k.toNat := by simp [bU, bvLimbsToU64_length, hbL]
  have hnUL : nU.length = k.toNat := by simp [nU, bvLimbsToU64_length, hnL]
  sym => fsteps_nogrp; tactic =>
    rename_i tPtr tBs _ htL _ m1 hm1 done hdone
    have hm1Eq : (Eq (tBs.At tPtr) ⋆ Eq m) m1 := by rw [bytes_eq_eq_At] at hm1; fperm hm1
    refine wpRoInd_zero_init_loop (by decide) htL hm1Eq fun m2 hm2 _ => ?_
    have hm2Reg : (region tPtr (8 * 66) ⋆ Eq m) m2 :=
      eq_At_to_region_sep (List.length_replicate ..) hm2
    obtain ⟨tInit, htInitL, hm2Arr⟩ := region_to_array64 66 tPtr (Eq m) m2 (by decide) hm2Reg
    let tPre := tInit.take (k.toNat + 2)
    let tSuf := tInit.drop (k.toNat + 2)
    have htPreL : tPre.length = k.toNat + 2 := List.length_take_of_le (by omega)
    have htSufL : tSuf.length = 66 - (k.toNat + 2) := by simp [tSuf, htInitL]
    have hk2Le66 : k.toNat + 2 + tSuf.length = 66 := by
      rw [htSufL]; exact Nat.add_sub_of_le (Nat.add_le_add_right hkLe64 2)
    rw [← List.take_append_drop (k.toNat + 2) tInit, array64_append, htPreL] at hm2Arr
    let Rloop : Mem 64 → Prop :=
      array64 (tPtr + BitVec.ofNat 64 (8 * (k.toNat + 2))) tSuf ⋆ Eq m
    have hm2Split : (array64 tPtr tPre ⋆ Rloop) m2 := by dsimp only [Rloop]; fperm hm2Arr
    -- Loop 1: zero t[0 .. k+2)
    have hk2 : (k + (2 : BitVec 64)).toNat = k.toNat + 2 := by
      rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    let Inv1 : Tup Val [i64] → Mem 64 → Prop := fun (idx, ()) ml =>
      idx.toNat ≤ k.toNat + 2 ∧
      (array64 tPtr (List.replicate idx.toNat 0#64 ++ tPre.drop idx.toNat) ⋆ Rloop) ml
    refine rsa_wpRoInd_loop_inv Inv1 (fun (idx, ()) _ => k.toNat + 2 - idx.toNat)
      (fun J1 hJ1 => hJ1 (0#64, ()) m2 ⟨Nat.zero_le _, by simpa using hm2Split⟩)
      (fun J1 (idx, ()) ml ⟨hile, hml⟩ ih1 => ?_)
    by_cases hlt1 : idx.toNat < k.toNat + 2
    · let cur := List.replicate idx.toNat 0#64 ++ tPre.drop idx.toNat
      have hcurL : cur.length = k.toNat + 2 := by simp [cur, htPreL]; omega
      have hmul : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) := bv64_mul8_eq_ofNat idx (by omega)
      obtain ⟨_, hml'⟩ := store_u64_array64 idx.toNat (by omega : idx.toNat < cur.length) 0#64 hml
      have hcurSet : cur.set idx.toNat 0#64 =
          List.replicate (idx.toNat + 1) 0#64 ++ tPre.drop (idx.toNat + 1) := by
        dsimp only [cur]
        rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
          List.drop_eq_getElem_cons (by omega : idx.toNat < tPre.length),
          List.set_cons_zero, List.replicate_succ', List.append_assoc, List.singleton_append]
      have hidx1 : (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat = idx.toNat + 1 := by
        have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
        rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hdec1 : k.toNat + 2 - (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
          k.toNat + 2 - idx.toNat := by rw [hidx1]; omega
      have hml'Eq : (array64 tPtr (cur.set idx.toNat 0#64) ⋆ Rloop)
          (Mem.storeInt ml (tPtr + idx * 8#64) 8 (0#64).toInt) := by
        have hstEq : storeMem ml i64 (tPtr + BitVec.ofNat 64 (8 * idx.toNat)) 0#64 =
            Mem.storeInt ml (tPtr + idx * 8#64) 8 (0#64).toInt := by
          rw [← hmul]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]
          rw [BitVec.setWidth_eq]
        rwa [hstEq] at hml'
      have hult1 : idx.ult (k + (2 : BitVec 64)) = true := by
        rw [BitVec.ult, hk2]; exact decide_eq_true hlt1
      dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        tactic => exact hdec1
        tactic => exact ⟨by rw [hidx1]; omega, by rw [hidx1, ← hcurSet]; exact hml'Eq⟩
    · have hidxEq : idx.toNat = k.toNat + 2 := by omega
      have hult1 : idx.ult (k + (2 : BitVec 64)) = false := by
        rw [BitVec.ult, hk2]; exact decide_eq_false hlt1
      rw [hidxEq, ← htPreL, List.drop_length, List.append_nil, htPreL] at hml
      let t0U : List UInt64 := List.replicate (k.toNat + 2) 0
      have ht0Eq : List.replicate (k.toNat + 2) 0#64 = u64LimbsToBv t0U := by
        simp [t0U, u64LimbsToBv]
      rw [ht0Eq] at hml
      have hrB_loop : FrameLimbs64Readable Rloop bPtr bLimbs := by
        intro mr hmr; rcases sep_iff.mp hmr with ⟨mS, _, huS, hdS, _, rfl⟩
        obtain ⟨R', hmB⟩ := hrB
        exact ⟨R' ⋆ Eq mS, by
          have h1 : (Eq mS ⋆ (array64 bPtr bLimbs ⋆ R')) mr :=
            sep_iff.mpr ⟨mS, m, huS, hdS, rfl, hmB⟩
          fperm h1⟩
      have hrN_loop : FrameLimbs64Readable Rloop nPtr nLimbs := by
        intro mr hmr; rcases sep_iff.mp hmr with ⟨mS, _, huS, hdS, _, rfl⟩
        obtain ⟨R', hmN⟩ := frameLimbs_of_eq_sep hmOut hrN m rfl
        exact ⟨R' ⋆ Eq mS, by
          have h1 : (Eq mS ⋆ (array64 nPtr nLimbs ⋆ R')) mr :=
            sep_iff.mpr ⟨mS, m, huS, hdS, rfl, hmN⟩
          fperm h1⟩
      have h0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
      dsimp only [Blocks.get]
      sym => fsteps_nogrp; tactic =>
        -- Loop 2: k CIOS steps
        let Inv2 : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m2l =>
          i.toNat ≤ k.toNat ∧
          (array64 tPtr (u64LimbsToBv (montMulLoop bU nU n0U (aU.take i.toNat) t0U)) ⋆ Rloop) m2l
        refine rsa_wpRoInd_loop_inv Inv2 (fun (i, ()) _ => k.toNat - i.toNat)
          (fun J2 hJ2 => hJ2 (0#64, ()) ml ⟨Nat.zero_le _, by simpa [montMulLoop] using hml⟩)
          (fun J2 (i, ()) m2l ⟨hile2, hm2l⟩ ih2 => ?_)
        by_cases hlt2 : i.toNat < k.toNat
        · have hiA : i.toNat < aLimbs.length := haL ▸ hlt2
          have hiAU : i.toNat < aU.length := haUL ▸ hlt2
          have hmul : i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) :=
            bv64_mul8_eq_ofNat i (Nat.lt_trans hlt2 hkLt61)
          let ai := aLimbs[i.toNat]'hiA
          have hldA : loadVal (roLoadMem ro.mem m2l) i64 (aPtr + i * 8#64) = some ai := by
            rw [hmul]
            have hrA_m2 : Limbs64Readable m2l aPtr aLimbs := by
              have h1 : ((array64 tPtr (u64LimbsToBv
                  (montMulLoop bU nU n0U (aU.take i.toNat) t0U)) ⋆
                  array64 (tPtr + BitVec.ofNat 64 (8 * (k.toNat + 2))) tSuf) ⋆ Eq m) m2l := by
                dsimp only [Rloop] at hm2l; fperm hm2l
              exact limbsReadable_of_sep_eq_m h1 hrA
            exact load_u64_readable_ro i.toNat hiA hrA_m2
          let tCurU := montMulLoop bU nU n0U (aU.take i.toNat) t0U
          have htCurL : tCurU.length = k.toNat + 2 := by
            have := montMulLoop_length bU nU n0U (hbUL.trans hnUL.symm) (hnUL ▸ hkPos)
              (aU.take i.toNat) t0U (by simp [t0U, hnUL])
            rwa [hnUL] at this
          have hStep1L : (ciosMulAdd tCurU bU (UInt64.ofBitVec ai)).length = k.toNat + 2 := by
            have := ciosMulAdd_length tCurU bU (UInt64.ofBitVec ai)
              (htCurL.trans (congrArg (· + 2) hbUL.symm))
            rwa [hbUL] at this
          have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
            have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
            rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt2 hkLt64)]
          have hdec2 : k.toNat - (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
              k.toNat - i.toNat := by rw [hi1]; exact Nat.sub_succ_lt_self k.toNat i.toNat hlt2
          dsimp only [Blocks.get]
          sym => fsteps_nogrp; tactic =>
            refine ⟨ai, hldA, ?_⟩
            refine rsa_wpRoInd_call_has (hint := .auto) hMulAdd
              (fun _ m3 => (array64 tPtr (u64LimbsToBv
                (ciosMulAdd tCurU bU (UInt64.ofBitVec ai))) ⋆ Rloop) m3)
              (by
                dsimp only [rsaCiosMulAddSpec, vals, Arg.val, lift2]
                rw [h0m, BitVec.add_zero]
                refine ⟨u64LimbsToBv tCurU, bLimbs, Rloop,
                  by rw [u64LimbsToBv_length, htCurL], hbL, hkLe, hm2l, hrB_loop, ?_⟩
                intro m3 hm3
                rw [bvLimbsToU64_u64LimbsToBv] at hm3; exact hm3)
              fun _ m3 hm3 => by
                sym => fsteps_nogrp; tactic =>
                  refine rsa_wpRoInd_call_has (hint := .auto) hRed
                    (fun _ m4 => (array64 tPtr (u64LimbsToBv
                      (ciosReduceStep (ciosMulAdd tCurU bU (UInt64.ofBitVec ai)) nU n0U)) ⋆
                        Rloop) m4)
                    (by
                      dsimp only [rsaCiosReduceStepSpec, vals, Arg.val, lift2]
                      rw [h0m, BitVec.add_zero]
                      refine ⟨u64LimbsToBv (ciosMulAdd tCurU bU (UInt64.ofBitVec ai)), nLimbs,
                        Rloop, hkPos, by rw [u64LimbsToBv_length, hStep1L], hnL, hkLe, hm3,
                        hrN_loop, ?_⟩
                      intro m4 hm4
                      rw [bvLimbsToU64_u64LimbsToBv] at hm4; exact hm4)
                    fun _ m4 hm4 => by
                      have htakeS : montMulLoop bU nU n0U (aU.take (i.toNat + 1)) t0U =
                          ciosReduceStep (ciosMulAdd tCurU bU (UInt64.ofBitVec ai)) nU n0U := by
                        rw [montMulLoop_take_succ bU nU aU n0U t0U i.toNat hiAU]
                        have haUi : aU[i.toNat]'hiAU = UInt64.ofBitVec ai := by
                          simp [aU, bvLimbsToU64, ai]
                        rw [haUi]
                      sym =>
                        fsteps_nogrp
                        tactic => exact hdec2
                        tactic => exact ⟨by rw [hi1]; exact hlt2, by rw [hi1, htakeS]; exact hm4⟩
        · -- After Loop 2: i = k, generalize tFinU so grind never unfolds montMulLoop
          have hiEq : i.toNat = k.toNat := Nat.le_antisymm hile2 (Nat.not_lt.mp hlt2)
          rw [hiEq, ← haUL, List.take_length] at hm2l
          have hQ' : ∀ m', (array64 outPtr (u64LimbsToBv
              (let tFin := montMulLoop bU nU n0U aU t0U
               let tLow := tFin.take k.toNat
               if tFin.getD k.toNat 0 != 0 || limbsGe tLow nU then
                 (limbsSubRaw tLow nU).1
               else tLow)) ⋆ R) m' → Q () m' := by
            intro m' hm'; apply hQ; dsimp only [montMulLimbs]; rw [hnUL]; exact hm'
          obtain ⟨tFinU, htFU⟩ : ∃ x, x = montMulLoop bU nU n0U aU t0U := ⟨_, rfl⟩
          have htFinL : tFinU.length = k.toNat + 2 := by
            rw [htFU]
            have := montMulLoop_length bU nU n0U (hbUL.trans hnUL.symm) (hnUL ▸ hkPos)
              aU t0U (by simp [t0U, hnUL])
            rwa [hnUL] at this
          rw [← htFU] at hm2l hQ'
          clear htFU hQ hrB_loop hrN_loop hml hm2Arr hm2Split hm2Reg hm2 hm1 hm1Eq hrA hrB
          let tFinBv := u64LimbsToBv tFinU
          have htFinBvL : tFinBv.length = k.toNat + 2 := by rw [u64LimbsToBv_length, htFinL]
          have hkLtFin : k.toNat < tFinBv.length :=
            htFinBvL ▸ Nat.lt_add_of_pos_right (by decide)
          let tkU := tFinU.getD k.toNat 0
          let tk := tFinBv[k.toNat]'hkLtFin
          have htkEq : tk = tkU.toBitVec := by
            simp [tk, tkU, tFinBv, u64LimbsToBv, htFinL]
          have hmulK : k * 8#64 = BitVec.ofNat 64 (8 * k.toNat) := bv64_mul8_eq_ofNat k hkLt61
          have hldTk : loadVal (roLoadMem ro.mem m2l) i64 (tPtr + k * 8#64) = some tk := by
            rw [hmulK]; exact load_u64_array64_ro k.toNat hkLtFin hm2l
          let tLowU := tFinU.take k.toNat
          let tLowBv := u64LimbsToBv tLowU
          have htLowL : tLowBv.length = k.toNat := by
            rw [u64LimbsToBv_length, List.length_take_of_le (htFinL ▸ Nat.le_add_right k.toNat 2)]
          have htFinSplit : tFinBv = tLowBv ++ tFinBv.drop k.toNat := by
            dsimp only [tLowBv, tLowU, tFinBv, u64LimbsToBv]
            rw [List.map_take, List.take_append_drop]
          -- Unpack Eq m into region outPtr (8*k) ⋆ R inside m2l:
          have hUnpack : (region outPtr (8 * k.toNat) ⋆
              (array64 tPtr tFinBv ⋆ array64 (tPtr + BitVec.ofNat 64 (8 * (k.toNat + 2))) tSuf ⋆
                R)) m2l := by
            have h1 : ((array64 tPtr tFinBv ⋆
                array64 (tPtr + BitVec.ofNat 64 (8 * (k.toNat + 2))) tSuf) ⋆ Eq m) m2l := by
              dsimp only [Rloop] at hm2l; fperm hm2l
            rcases sep_iff.mp h1 with ⟨mT, _, hu, hd, hmT, rfl⟩
            have h2 : ((array64 tPtr tFinBv ⋆
                array64 (tPtr + BitVec.ofNat 64 (8 * (k.toNat + 2))) tSuf) ⋆
                (region outPtr (8 * k.toNat) ⋆ R)) m2l :=
              sep_iff.mpr ⟨mT, m, hu, hd, hmT, hmOut⟩
            fperm h2
          let Rtail : Mem 64 → Prop :=
            array64 tPtr tFinBv ⋆ array64 (tPtr + BitVec.ofNat 64 (8 * (k.toNat + 2))) tSuf ⋆ R
          have hrT_tail : FrameLimbs64Readable Rtail tPtr tLowBv := by
            intro mr hmr
            dsimp only [Rtail] at hmr
            rw [htFinSplit, array64_append, sep_assoc, sep_assoc] at hmr
            exact ⟨_, hmr⟩
          have hrN_tail : FrameLimbs64Readable Rtail nPtr nLimbs :=
            frameLimbs_of_sep_right hrN
          have hrT_m2 : Limbs64Readable m2l tPtr tLowBv := by
            have h1 : (array64 tPtr (tLowBv ++ tFinBv.drop k.toNat) ⋆ Rloop) m2l := by
              rwa [← htFinSplit]
            rw [array64_append] at h1
            exact ⟨array64 (tPtr + BitVec.ofNat 64 (8 * tLowBv.length)) (tFinBv.drop k.toNat) ⋆
              Rloop, by rw [sep_assoc] at h1; exact h1⟩
          have hrN_m2 : Limbs64Readable m2l nPtr nLimbs :=
            limbsReadable_of_sep_right hUnpack hrN_tail
          have hUnpackBox : True → (region outPtr (8 * k.toNat) ⋆ Rtail) m2l := fun _ => hUnpack
          clear hUnpack hm2l hmOut htFinSplit
          dsimp only [Blocks.get]
          sym => fsteps_nogrp; tactic =>
            rename_i Jdone hJdone
            have hUnpack := hUnpackBox trivial
            have hDoneOk : ∀ mFin,
                (∃ mOut, (Eq mOut ⋆ region tPtr 528) mFin ∧ Q () mOut) → Jdone () mFin :=
              fun mFin h => hJdone () mFin (hdone () mFin h)
            have hSubOk : (tkU != 0 || limbsGe tLowU nU) = true → J () m2l := by
              intro hcond
              apply hJ () m2l
              sym => fsteps_nogrp; tactic =>
                refine rsa_wpRoInd_call_has (hint := .auto) hSub
                  (fun _ m4 => (array64 outPtr (u64LimbsToBv (limbsSubRaw tLowU nU).1) ⋆
                    Rtail) m4)
                  (by
                    dsimp only [bsslRsaLimbsSubRawSpec, vals, Arg.val, lift2]
                    try rw [h0m, BitVec.add_zero]
                    refine ⟨hkLe, Or.inr ⟨tLowBv, nLimbs, Rtail, htLowL, hnL, hUnpack,
                      hrT_tail, hrN_tail, fun m4 hm4 => by
                        rw [bvLimbsToU64_u64LimbsToBv] at hm4; exact hm4⟩⟩)
                  fun _ m4 hm4 => by
                    have hmmEq : (if tFinU.getD k.toNat 0 != 0 || limbsGe tLowU nU then
                        (limbsSubRaw tLowU nU).1 else tLowU) = (limbsSubRaw tLowU nU).1 := by
                      change (if tkU != 0 || limbsGe tLowU nU then _ else _) = _
                      simp [hcond]
                    obtain ⟨mOut, hmOutRec, hmOutP⟩ :=
                      reclaim_t66_out htFinBvL hk2Le66 hm4
                    have hQmOut : Q () mOut := by apply hQ'; rw [hmmEq]; exact hmOutP
                    exact hDoneOk m4 ⟨mOut, hmOutRec, hQmOut⟩
            clear hJ hJdone hdone
            refine ⟨tk, hldTk, ?_⟩
            by_cases htk0 : tk = 0#64
            · have htkU0 : tkU = 0 := by
                apply UInt64.eq_of_toBitVec_eq; rw [← htkEq, htk0]; rfl
              sym => fsteps_nogrp; tactic =>
                refine rsa_wpRoInd_call_has (hint := .auto) hGe
                  (fun r m3 => r.1 = (if limbsGe tLowU nU then 1#32 else 0#32) ∧ m2l = m3)
                  (by
                    dsimp only [bsslRsaLimbsGeSpec, vals, Arg.val, lift2]
                    rw [h0m, BitVec.add_zero]
                    refine ⟨tLowBv, nLimbs, htLowL, hnL, hkLe, hrT_m2, hrN_m2, ?_⟩
                    rw [bvLimbsToU64_u64LimbsToBv]; exact ⟨rfl, rfl⟩)
                  fun ⟨rc, ⟨⟩⟩ m3 ⟨hrc, hm3⟩ => by
                    subst hrc; cases hm3
                    cases hge : limbsGe tLowU nU with
                    | true =>
                      simp only [↓reduceIte]
                      sym => fsteps_nogrp; tactic =>
                        simp [hge]
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨initOut, hioL, hmOutArr⟩ :=
                        region_to_array64 k.toNat outPtr Rtail m2l hk8Le hUnpack
                      sym => fsteps_nogrp; tactic =>
                        refine mont_mul_copy_loop hkLt61 hkLt64 htLowL hioL hmOutArr hrT_tail
                          fun m3l hm3l => ?_
                        have hmmEq : (if tFinU.getD k.toNat 0 != 0 || limbsGe tLowU nU then
                            (limbsSubRaw tLowU nU).1 else tLowU) = tLowU := by
                          change (if tkU != 0 || limbsGe tLowU nU then _ else _) = _
                          simp [htkU0, hge]
                        obtain ⟨mOut, hmOutRec, hmOutP⟩ :=
                          reclaim_t66_out htFinBvL hk2Le66 hm3l
                        have hQmOut : Q () mOut := by apply hQ'; rw [hmmEq]; exact hmOutP
                        exact hDoneOk m3l ⟨mOut, hmOutRec, hQmOut⟩
            · have htkUne : tkU ≠ 0 := fun h => htk0 (htkEq.trans (congrArg UInt64.toBitVec h))
              have htk1 : (tkU != 0) = true := bne_iff_ne.mpr htkUne
              sym => fsteps_nogrp; tactic =>
                first
                | exact hSubOk (by simp [htk1])
                | simp [htk1]

#assert_std3 bssl_rsa_mont_mul_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
