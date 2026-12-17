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
# FrameCalc V2.9 WP Proof of `bssl_rsa_mod_exp_pub`

Proves `bssl_rsa_mod_exp_pub_wp` against `bsslRsaModExpPubSpec`: validates inputs, computes
`n0`, `R² mod n`, Montgomery-domain `base_m`, runs the `e = 65537` fast path or general binary
square-and-multiply in Montgomery domain, and converts back to standard domain matching
`Ref.RsaPss.montModExp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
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

private theorem limbsSubRawAux_len :
    ∀ (a b : List UInt64) (bw : UInt64), a.length = b.length →
      (limbsSubRawAux a b bw).1.length = a.length
  | [], [], _, _ => by simp [limbsSubRawAux]
  | _ :: as, _ :: bs, bw, h => by
    simp only [limbsSubRawAux, List.length_cons]
    exact congrArg Nat.succ (limbsSubRawAux_len as bs _ (Nat.succ.inj h))
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h

private theorem limbsShl1Aux_len :
    ∀ (r : List UInt64) (c : UInt64), (limbsShl1Aux r c).1.length = r.length
  | [], _ => rfl
  | _ :: rs, c => by
    simp only [limbsShl1Aux, List.length_cons]
    exact congrArg Nat.succ (limbsShl1Aux_len rs _)

private theorem limbsDoubleModN_len :
    ∀ (s : Nat) (r n : List UInt64), r.length = n.length →
      (limbsDoubleModN s r n).length = n.length
  | 0, _, _, h => h
  | s + 1, r, n, h => by
    dsimp only [limbsDoubleModN]
    apply limbsDoubleModN_len s _ n
    dsimp only [limbsDoubleMod]
    split
    · exact (limbsSubRawAux_len _ _ _ ((limbsShl1Aux_len r 0).trans h)).trans
        ((limbsShl1Aux_len r 0).trans h)
    · exact (limbsShl1Aux_len r 0).trans h

private theorem montR2ModN_len (n : List UInt64) (hk : 0 < n.length) :
    (montR2ModN n).length = n.length := by
  dsimp only [montR2ModN]
  rw [show (n.length == 0) = false from beq_eq_false_iff_ne.mpr (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact limbsDoubleModN_len _ _ _ (by simp; omega)

private theorem montMulLimbs_len (a b n : List UInt64) (n0 : UInt64)
    (hb : b.length = n.length) (hn : 0 < n.length) :
    (montMulLimbs a b n n0).length = n.length := by
  have h1 : ∀ (ts bs : List UInt64) (ai c : UInt64),
      ts.length = bs.length → (ciosMulAddLoop ts bs ai c).1.length = ts.length := by
    intro ts; induction ts with
    | nil => intro bs _ _ h; cases bs with | nil => rfl | cons _ _ => simp at h
    | cons _ ts ih =>
      intro bs ai c h; cases bs with
      | nil => simp at h
      | cons _ bs =>
        simp only [ciosMulAddLoop, List.length_cons]
        exact congrArg Nat.succ (ih bs ai _ (Nat.succ.inj h))
  have h2 : ∀ (ts ns : List UInt64) (m c : UInt64),
      ts.length = ns.length → (ciosRedLoop ts ns m c).1.length = ts.length := by
    intro ts; induction ts with
    | nil => intro ns _ _ h; cases ns with | nil => rfl | cons _ _ => simp at h
    | cons _ ts ih =>
      intro ns m c h; cases ns with
      | nil => simp at h
      | cons _ ns =>
        simp only [ciosRedLoop, List.length_cons]
        exact congrArg Nat.succ (ih ns m _ (Nat.succ.inj h))
  have hstep : ∀ (t : List UInt64) (ai : UInt64), t.length = n.length + 2 →
      (ciosReduceStep (ciosMulAdd t b ai) n n0).length = n.length + 2 := by
    intro t ai ht
    have hmL : (ciosMulAdd t b ai).length = n.length + 2 := by
      dsimp only [ciosMulAdd]
      rw [List.length_append, h1 _ _ _ _ (by rw [List.length_take_of_le (by omega)]),
        List.length_take_of_le (by omega), hb]
      rfl
    dsimp only [ciosReduceStep]
    rw [List.length_append, h2 _ _ _ _ (by
      rw [List.length_take_of_le (by rw [List.length_drop]; omega), List.length_drop]),
      List.length_take_of_le (by rw [List.length_drop]; omega)]
    simp; omega
  have hloop : ∀ (xs t : List UInt64), t.length = n.length + 2 →
      (montMulLoop b n n0 xs t).length = n.length + 2 := by
    intro xs; induction xs with
    | nil => intro t ht; exact ht
    | cons ai rest ih => intro t ht; exact ih _ (hstep t ai ht)
  have htFL : (montMulLoop b n n0 a (List.replicate (n.length + 2) 0)).length = n.length + 2 :=
    hloop a _ (List.length_replicate)
  have hlowL : ((montMulLoop b n n0 a (List.replicate (n.length + 2) 0)).take n.length).length =
      n.length := List.length_take_of_le (by omega)
  dsimp only [montMulLimbs]
  split
  · exact (limbsSubRawAux_len _ _ _ hlowL).trans hlowL
  · exact hlowL

private theorem montSqrN_len (n : List UInt64) (n0 : UInt64) (hn : 0 < n.length) :
    ∀ (s : Nat) (acc : List UInt64), acc.length = n.length →
      (montSqrN n n0 s acc).length = n.length
  | 0, _, h => h
  | s + 1, acc, h =>
    montSqrN_len n n0 hn s _ (montMulLimbs_len acc acc n n0 h hn)

private theorem montSqrN_succ_right (n : List UInt64) (n0 : UInt64) :
    ∀ (s : Nat) (acc : List UInt64),
      montMulLimbs (montSqrN n n0 s acc) (montSqrN n n0 s acc) n n0 =
        montSqrN n n0 (s + 1) acc
  | 0, _ => rfl
  | s + 1, acc => montSqrN_succ_right n n0 s (montMulLimbs acc acc n n0)

private theorem montExpBits_len (baseM n : List UInt64) (n0 e : UInt64)
    (hb : baseM.length = n.length) (hn : 0 < n.length) :
    ∀ (bit : Nat) (acc : List UInt64), acc.length = n.length →
      (montExpBits baseM n n0 e bit acc).length = n.length
  | 0, _, h => h
  | bit + 1, acc, h => by
    dsimp only [montExpBits]
    apply montExpBits_len baseM n n0 e hb hn bit
    split
    · exact montMulLimbs_len _ baseM n n0 hb hn
    · exact montMulLimbs_len acc acc n n0 h hn

private theorem modexp_sep_subst_eq_l {P Q : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ P) m1) (h0 : Q m0) : (Q ⋆ P) m1 := by
  rcases sep_iff.mp h1 with ⟨_, mP, hu, hd, rfl, hP⟩
  exact sep_iff.mpr ⟨m0, mP, hu, hd, h0, hP⟩

private theorem modexp_frame_n {m : Mem 64} {outPtr nPtr : BitVec 64} {k : Nat}
    {nLimbs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hmOut : (region outPtr (8 * k) ⋆ R) m) (hrN : FrameLimbs64Readable R nPtr nLimbs) :
    FrameLimbs64Readable (Eq m) nPtr nLimbs := by
  intro mr hmr; subst hmr
  rcases sep_iff.mp hmOut with ⟨mO, mR, hu, hd, _, hR⟩
  obtain ⟨R', hmR⟩ := hrN mR hR
  exact ⟨R' ⋆ Eq mO, by
    have h1 : (Eq mO ⋆ (array64 nPtr nLimbs ⋆ R')) m := sep_iff.mpr ⟨mO, mR, hu, hd, rfl, hmR⟩
    fperm h1⟩

private theorem modexp_frame_extend {P R : Mem 64 → Prop} {p : BitVec 64}
    {xs : List (BitVec 64)} (hr : FrameLimbs64Readable R p xs) :
    FrameLimbs64Readable (P ⋆ R) p xs := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, _, hR⟩
  obtain ⟨R', hm2⟩ := hr m2 hR
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (array64 p xs ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
    fperm h1⟩

private theorem modexp_readable_of_sep_eq {m m' : Mem 64} {P : Mem 64 → Prop}
    {p : BitVec 64} {xs : List (BitVec 64)}
    (h : (P ⋆ Eq m) m') (hr : Limbs64Readable m p xs) : Limbs64Readable m' p xs := by
  rcases sep_iff.mp h with ⟨m1, _, hu, hd, _, rfl⟩
  obtain ⟨R', hm⟩ := hr
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (array64 p xs ⋆ R')) m' := sep_iff.mpr ⟨m1, m, hu, hd, rfl, hm⟩
    fperm h1⟩

private theorem modexp_split512 (p : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    region p 512 =
      (region p (8 * k) ⋆ region (p + BitVec.ofNat 64 (8 * k)) (512 - 8 * k)) := by
  have h := region_split (a := p) (n1 := 8 * k) (n2 := 512 - 8 * k) (by omega)
  rwa [show 8 * k + (512 - 8 * k) = 512 by omega] at h

private theorem modexp_reclaim3 {rrPtr bmPtr accPtr outPtr : BitVec 64} {k : Nat}
    {rrBv bmBv accBv outBv : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hk : k ≤ 64) (hrrL : rrBv.length = k) (hbmL : bmBv.length = k) (haccL : accBv.length = k)
    (hm' : (array64 outPtr outBv ⋆ array64 rrPtr rrBv ⋆ array64 bmPtr bmBv ⋆
      array64 accPtr accBv ⋆
      region (rrPtr + BitVec.ofNat 64 (8 * k)) (512 - 8 * k) ⋆
      region (bmPtr + BitVec.ofNat 64 (8 * k)) (512 - 8 * k) ⋆
      region (accPtr + BitVec.ofNat 64 (8 * k)) (512 - 8 * k) ⋆ R) m') :
    ∃ mA mB mOut,
      (Eq mA ⋆ region accPtr 512) m' ∧
      (Eq mB ⋆ region bmPtr 512) mA ∧
      (Eq mOut ⋆ region rrPtr 512) mB ∧
      (array64 outPtr outBv ⋆ R) mOut := by
  have h1 := array64_to_region rrBv rrPtr _ m' (by omega) (by fperm hm')
  rw [hrrL] at h1
  have h2 := array64_to_region bmBv bmPtr _ m' (by omega) (by fperm h1)
  rw [hbmL] at h2
  have h3 := array64_to_region accBv accPtr _ m' (by omega) (by fperm h2)
  rw [haccL] at h3
  have h4 : (region accPtr 512 ⋆ region bmPtr 512 ⋆ region rrPtr 512 ⋆
      (array64 outPtr outBv ⋆ R)) m' := by
    rw [modexp_split512 accPtr k hk, modexp_split512 bmPtr k hk, modexp_split512 rrPtr k hk]
    fperm h3
  rcases sep_iff.mp (by fperm h4 :
    ((region bmPtr 512 ⋆ region rrPtr 512 ⋆ (array64 outPtr outBv ⋆ R)) ⋆
      region accPtr 512) m') with ⟨mA, mAcc, huA, hdA, hmA, hAcc⟩
  rcases sep_iff.mp (by fperm hmA :
    ((region rrPtr 512 ⋆ (array64 outPtr outBv ⋆ R)) ⋆ region bmPtr 512) mA) with
    ⟨mB, mBm, huB, hdB, hmB, hBm⟩
  rcases sep_iff.mp (by fperm hmB :
    ((array64 outPtr outBv ⋆ R) ⋆ region rrPtr 512) mB) with
    ⟨mOut, mRr, huR, hdR, hmOut, hRr⟩
  exact ⟨mA, mB, mOut,
    sep_iff.mpr ⟨mA, mAcc, huA, hdA, rfl, hAcc⟩,
    sep_iff.mpr ⟨mB, mBm, huB, hdB, rfl, hBm⟩,
    sep_iff.mpr ⟨mOut, mRr, huR, hdR, rfl, hRr⟩,
    hmOut⟩

private theorem bv64_shr_u32_eq (e : BitVec 64) (sh : BitVec 32) (hsh : sh.toNat ≤ 31) :
    ((e >>> ((BitVec.setWidth 64 sh).toNat % 64)) &&& 1#64) =
      (((UInt64.ofBitVec e) >>> UInt64.ofNat sh.toNat) &&& 1).toBitVec := by
  have hz : (BitVec.setWidth 64 sh).toNat % 64 = sh.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hu : (UInt64.ofNat sh.toNat).toNat % 64 = sh.toNat := by
    change (sh.toNat % 2 ^ 64) % 64 = sh.toNat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [hz, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  change (e.toNat >>> sh.toNat) &&& 1 =
    ((e.toNat >>> ((UInt64.ofNat sh.toNat).toNat % 64)) &&& 1)
  rw [hu]

private theorem montModExp_some_of_guards {baseU nU : List UInt64} {eU : UInt64} {k : Nat}
    (hkPos : 0 < k) (hbL : baseU.length = k) (hnL : nU.length = k)
    (hoddN : (nU.getD 0 0 &&& 1) ≠ 0)
    (heLo : ¬ (eU < 3)) (heOdd : (eU &&& 1) ≠ 0) (heHi : ¬ (eU > 0xffffffff))
    (hgeF : limbsGe baseU nU = false) :
    let n0U := montN0 (nU.getD 0 0)
    let rrU := montR2ModN nU
    let baseMU := montMulLimbs baseU rrU nU n0U
    let accFinalU :=
      if eU == 65537 then montMulLimbs (montSqrN nU n0U 16 baseMU) baseMU nU n0U
      else montExpBits baseMU nU n0U eU (highestBit32Aux 31 eU) baseMU
    let oneU := (1 : UInt64) :: List.replicate (k - 1) 0
    montModExp baseU nU eU = some (montMulLimbs accFinalU oneU nU n0U) := by
  dsimp only [montModExp]
  rw [hnL]
  have h1 : (k == 0 || baseU.length != k) = false := by simp [hbL, show k ≠ 0 by omega]
  have h2 : ((nU.getD 0 0 &&& 1) == 0) = false := beq_eq_false_iff_ne.mpr hoddN
  have h3 : (decide (eU < 3) || ((eU &&& 1) == 0) || decide (eU > 0xffffffff)) = false := by
    simp [heLo, heHi, heOdd]
  rw [h1, h2, h3, hgeF]
  simp

private theorem modexp_step_mul {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint : InlineHint}
    (hMul : Γ.Has "bssl_rsa_mont_mul" bsslRsaMontMulSpec)
    {outPtr aPtr bPtr nPtr n0 k : BitVec 64}
    {aU bU nU : List UInt64} {R_m : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [] → Expr Val Cont rs}
    (hkPos : 0 < k.toNat) (hkLe : k.toNat ≤ rsaMaxLimbs)
    (haL : aU.length = k.toNat) (hbL : bU.length = k.toNat) (hnL : nU.length = k.toNat)
    (hrA : Limbs64Readable m aPtr (u64LimbsToBv aU))
    (hrB : Limbs64Readable m bPtr (u64LimbsToBv bU))
    (hmOut : (region outPtr (8 * k.toNat) ⋆ R_m) m)
    (hrN : FrameLimbs64Readable R_m nPtr (u64LimbsToBv nU))
    (hk : ∀ m', (array64 outPtr (u64LimbsToBv (montMulLimbs aU bU nU (UInt64.ofBitVec n0))) ⋆
      R_m) m' → wpRoInd ro Γ Ψ Q X (kCont ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_rsa_mont_mul" (as := [i64, i64, i64, i64, i64, i64]) (bs := []) (hint := hint)
        (Arg.var outPtr, Arg.var aPtr, Arg.var bPtr, Arg.var nPtr, Arg.var n0, Arg.var k, ())
        kCont) m := by
  refine rsa_wpRoInd_call_has (hint := hint) hMul
    (fun _ m' => (array64 outPtr
      (u64LimbsToBv (montMulLimbs aU bU nU (UInt64.ofBitVec n0))) ⋆ R_m) m')
    (by
      dsimp only [bsslRsaMontMulSpec, vals, Arg.val]
      refine ⟨hkPos, hkLe, u64LimbsToBv aU, u64LimbsToBv bU, u64LimbsToBv nU, R_m,
        by rw [u64LimbsToBv_length, haL], by rw [u64LimbsToBv_length, hbL],
        by rw [u64LimbsToBv_length, hnL], hrA, hrB, hmOut, hrN, fun m' hm' => ?_⟩
      simpa only [bvLimbsToU64_u64LimbsToBv] using hm')
    fun _ m' hm' => hk m' hm'

private theorem modexp_null_or_k_bad {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {outPtr basePtr nPtr e k : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hbad : outPtr = 0#64 ∨ basePtr = 0#64 ∨ nPtr = 0#64 ∨ k.toNat < 32 ∨ k.toNat > rsaMaxLimbs)
    (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_rsa_mod_exp_pub_body (outPtr, basePtr, nPtr, e, k, ()) m Q X := by
  unfold Func.wpRoInd bssl_rsa_mod_exp_pub_body
  by_cases ho : outPtr = 0#64
  · subst ho; sym => fsteps_nogrp
  by_cases hb : basePtr = 0#64
  · subst hb; sym => fsteps_nogrp
  by_cases hn : nPtr = 0#64
  · subst hn; sym => fsteps_nogrp
  by_cases hkLo : k.toNat < 32
  · sym => fsteps_nogrp
  have hkHi : 64 < k.toNat := by
    have h64 : rsaMaxLimbs = 64 := rfl
    rcases hbad with h | h | h | h | h
    · exact absurd h ho
    · exact absurd h hb
    · exact absurd h hn
    · exact absurd h hkLo
    · omega
  sym => fsteps_nogrp

private theorem modexp_copy_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {dstPtr srcPtr k : BitVec 64}
    {srcBv initDst : List (BitVec 64)} {R_c : Mem 64 → Prop} {m0 : Mem 64}
    {kExit : Expr Val Cont rs}
    (hkLe : k.toNat ≤ 64) (hsrcL : srcBv.length = k.toNat) (hdstL : initDst.length = k.toNat)
    (hm0 : (array64 dstPtr initDst ⋆ R_c) m0) (hrSrc : FrameLimbs64Readable R_c srcPtr srcBv)
    (hExit : ∀ ml, (array64 dstPtr srcBv ⋆ R_c) ml → wpRoInd ro Γ Ψ Q X kExit ml) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var p.1, Arg.var k, ()) } fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ { code := .mul i64, args := (Arg.var p.1, Arg.imm (8 : BitVec 64), ()) }
              fun p2 =>
             .let_ { code := .add i64, args := (Arg.var dstPtr, Arg.var p2.1, ()) } fun p3 =>
             .let_ { code := .mul i64, args := (Arg.var p.1, Arg.imm (8 : BitVec 64), ()) }
              fun p4 =>
             .let_ { code := .add i64, args := (Arg.var srcPtr, Arg.var p4.1, ()) } fun p5 =>
             .load i64 (Arg.var p5.1) fun ld =>
             .store (Arg.var ld) (Arg.var p3.1)
               (.let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun p6 =>
                .let_ { code := .add i64, args := (Arg.var p.1, Arg.var p6.1, ()) } fun p7 =>
                .jump Js.1 (Arg.var p7.1, ())))
            kExit) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), ()))) m0 := by
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (idx, ()) ml =>
    idx.toNat ≤ k.toNat ∧
    (array64 dstPtr (srcBv.take idx.toNat ++ initDst.drop idx.toNat) ⋆ R_c) ml
  refine rsa_wpRoInd_loop_inv Inv (fun (idx, ()) _ => k.toNat - idx.toNat)
    (fun J hJ => hJ (0#64, ()) m0 ⟨Nat.zero_le _, by simpa using hm0⟩)
    (fun J (idx, ()) ml ⟨hile, hml⟩ ih => ?_)
  by_cases hlt : idx.toNat < k.toNat
  · let cur := srcBv.take idx.toNat ++ initDst.drop idx.toNat
    have hpref : (srcBv.take idx.toNat).length = idx.toNat :=
      List.length_take_of_le (by omega)
    have hmul : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) := bv64_mul8_eq_ofNat idx (by omega)
    let vj := srcBv[idx.toNat]'(by omega)
    have hld : loadVal (roLoadMem ro.mem ml) i64 (srcPtr + idx * 8#64) = some vj := by
      rw [hmul]; exact load_u64_frame_ro idx.toNat (by omega) hml hrSrc
    have hcurSet : cur.set idx.toNat vj =
        srcBv.take (idx.toNat + 1) ++ initDst.drop (idx.toNat + 1) := by
      dsimp only [cur, vj]
      rw [List.take_succ_eq_append_getElem (by omega), List.set_append_right _ _ (by omega),
        hpref, Nat.sub_self, List.drop_eq_getElem_cons (by omega : idx.toNat < initDst.length),
        List.set_cons_zero, List.append_assoc, List.singleton_append]
    have hidx1 : (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat = idx.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : k.toNat - (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        k.toNat - idx.toNat := by rw [hidx1]; omega
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      refine ⟨vj, hld, ?_⟩
      sym =>
        fsteps_nogrp
        tactic => exact hdec
        tactic =>
          rename_i m' pk pk_h _ hm'
          refine ⟨by rw [hidx1]; omega, ?_⟩
          rw [hidx1, ← hcurSet]
          have hdiv : (idx * 8#64).toNat / 8 = idx.toNat := by
            rw [hmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          rw [pk_h, hdiv] at hm'; exact hm'
  · have hidxEq : idx.toNat = k.toNat := by omega
    rw [hidxEq, ← hsrcL, List.take_length, hsrcL, ← hdstL, List.drop_length,
      List.append_nil] at hml
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hExit ml hml

private theorem modexp_zero_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {rrPtr k : BitVec 64}
    {initRr : List (BitVec 64)} {R_z : Mem 64 → Prop} {m0 : Mem 64}
    {kExit : Expr Val Cont rs}
    (hkLe : k.toNat ≤ 64) (hrrL : initRr.length = k.toNat)
    (hm0 : (array64 rrPtr initRr ⋆ R_z) m0)
    (hExit : ∀ ml, (array64 rrPtr (List.replicate k.toNat 0#64) ⋆ R_z) ml →
      wpRoInd ro Γ Ψ Q X kExit ml) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var p.1, Arg.var k, ()) } fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ { code := .mul i64, args := (Arg.var p.1, Arg.imm (8 : BitVec 64), ()) }
              fun p2 =>
             .let_ { code := .add i64, args := (Arg.var rrPtr, Arg.var p2.1, ()) } fun p3 =>
             .store (t := i64) (Arg.imm (0 : BitVec 64)) (Arg.var p3.1)
               (.let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun p4 =>
                .let_ { code := .add i64, args := (Arg.var p.1, Arg.var p4.1, ()) } fun p5 =>
                .jump Js.1 (Arg.var p5.1, ())))
            kExit) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), ()))) m0 := by
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (z, ()) mz =>
    z.toNat ≤ k.toNat ∧
    (array64 rrPtr (List.replicate z.toNat 0#64 ++ initRr.drop z.toNat) ⋆ R_z) mz
  refine rsa_wpRoInd_loop_inv Inv (fun (z, ()) _ => k.toNat - z.toNat)
    (fun J hJ => hJ (0#64, ()) m0 ⟨Nat.zero_le _, by simpa using hm0⟩)
    (fun J (z, ()) mz ⟨hzle, hmz⟩ ih => ?_)
  by_cases hlt : z.toNat < k.toNat
  · let cur := List.replicate z.toNat 0#64 ++ initRr.drop z.toNat
    have hmul : z * 8#64 = BitVec.ofNat 64 (8 * z.toNat) := bv64_mul8_eq_ofNat z (by omega)
    have hcurSet : cur.set z.toNat 0#64 =
        List.replicate (z.toNat + 1) 0#64 ++ initRr.drop (z.toNat + 1) := by
      dsimp only [cur]
      rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : z.toNat < initRr.length),
        List.set_cons_zero, List.replicate_succ', List.append_assoc, List.singleton_append]
    have hz1 : (z + BitVec.signExtend 64 (1 : BitVec 32)).toNat = z.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : k.toNat - (z + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        k.toNat - z.toNat := by rw [hz1]; omega
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      tactic => exact hdec
      tactic =>
        rename_i m' pk pk_h _ hm'
        refine ⟨by rw [hz1]; omega, ?_⟩
        rw [hz1, ← hcurSet]
        have hdiv : (z * 8#64).toNat / 8 = z.toNat := by
          rw [hmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [pk_h, hdiv] at hm'; exact hm'
  · have hzEq : z.toNat = k.toNat := by omega
    rw [hzEq, ← hrrL, List.drop_length, List.append_nil, hrrL] at hmz
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hExit mz hmz

private theorem modexp_sqr16_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} (hMul : Γ.Has "bssl_rsa_mont_mul" bsslRsaMontMulSpec)
    {accPtr nPtr n0 k : BitVec 64} {baseMU nU : List UInt64} {R_acc : Mem 64 → Prop} {m0 : Mem 64}
    {kExit : Expr Val Cont rs}
    (hkPos : 0 < k.toNat) (hkLe : k.toNat ≤ 64)
    (hbmL : baseMU.length = k.toNat) (hnL : nU.length = k.toNat)
    (hm0 : (array64 accPtr (u64LimbsToBv baseMU) ⋆ R_acc) m0)
    (hrN : FrameLimbs64Readable R_acc nPtr (u64LimbsToBv nU))
    (hExit : ∀ ms, (array64 accPtr (u64LimbsToBv (montSqrN nU (UInt64.ofBitVec n0) 16 baseMU)) ⋆
      R_acc) ms → wpRoInd ro Γ Ψ Q X kExit ms) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { code := .cmp .ult i64 .bool rfl,
                  args := (Arg.var p.1, Arg.imm (16 : BitVec 64), ()) }
            fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun q1 =>
             .let_ { code := .mul i64, args := (Arg.var q1.1, Arg.imm (8 : BitVec 64), ()) }
               fun q2 =>
             .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var q2.1, ()) } fun q3 =>
             .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun q4 =>
             .let_ { code := .mul i64, args := (Arg.var q4.1, Arg.imm (8 : BitVec 64), ()) }
               fun q5 =>
             .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var q5.1, ()) } fun q6 =>
             .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun q7 =>
             .let_ { code := .mul i64, args := (Arg.var q7.1, Arg.imm (8 : BitVec 64), ()) }
               fun q8 =>
             .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var q8.1, ()) } fun q9 =>
             .call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bssl_rsa_mont_mul"
               (Arg.var q3.1, Arg.var q6.1, Arg.var q9.1,
                 Arg.var (t := i64) nPtr, Arg.var (t := i64) n0, Arg.var (t := i64) k, ())
               fun _ =>
               .let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun r1 =>
               .let_ { code := .add i64, args := (Arg.var p.1, Arg.var r1.1, ()) } fun r2 =>
               .jump Js.1 (Arg.var r2.1, ()))
            kExit) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), ()))) m0 := by
  have h0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  let n0U := UInt64.ofBitVec n0
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (s, ()) ms =>
    s.toNat ≤ 16 ∧ (array64 accPtr (u64LimbsToBv (montSqrN nU n0U s.toNat baseMU)) ⋆ R_acc) ms
  refine rsa_wpRoInd_loop_inv Inv (fun (s, ()) _ => 16 - s.toNat)
    (fun J hJ => hJ (0#64, ()) m0 ⟨Nat.zero_le _, by simpa [montSqrN] using hm0⟩)
    (fun J (s, ()) ms ⟨hsle, hms⟩ ih => ?_)
  by_cases hlt : s.toNat < 16
  · let curS := montSqrN nU n0U s.toNat baseMU
    have hcurSL : curS.length = k.toNat := by
      rw [← hnL]; exact montSqrN_len nU n0U (by omega) s.toNat baseMU (by omega)
    have hmsReg : (region accPtr (8 * k.toNat) ⋆ R_acc) ms := by
      have h := array64_to_region (u64LimbsToBv curS) accPtr R_acc ms
        (by rw [u64LimbsToBv_length, hcurSL]; omega) hms
      rwa [u64LimbsToBv_length, hcurSL] at h
    have hs1 : (s + BitVec.signExtend 64 (1 : BitVec 32)).toNat = s.toNat + 1 := by
      have h1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [h1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : 16 - (s + BitVec.signExtend 64 (1 : BitVec 32)).toNat < 16 - s.toNat := by
      rw [hs1]; omega
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      have h0a : ∀ p : BitVec 64,
          p + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = p :=
        fun p => by rw [h0m, BitVec.add_zero]
      refine modexp_step_mul hMul hkPos hkLe hcurSL hcurSL hnL
        (by rw [h0a]; exact ⟨R_acc, hms⟩) (by rw [h0a]; exact ⟨R_acc, hms⟩)
        (by rw [h0a]; exact hmsReg) hrN fun ms' hms' => by
          rw [h0a, show UInt64.ofBitVec n0 = n0U from rfl, montSqrN_succ_right] at hms'
          sym =>
            fsteps_nogrp
            tactic => exact hdec
            tactic => exact ⟨by rw [hs1]; omega, by rw [hs1]; exact hms'⟩
  · have hsEq : s.toNat = 16 := by omega
    rw [hsEq] at hms
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hExit ms hms

private theorem modexp_general_bit_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    (hMul : Γ.Has "bssl_rsa_mont_mul" bsslRsaMontMulSpec)
    {accPtr bmPtr nPtr n0 e k : BitVec 64} {top : BitVec 32}
    {baseMU nU accFinalU : List UInt64} {R_acc : Mem 64 → Prop} {m0 : Mem 64}
    {Jafter : Cont []}
    (hkPos : 0 < k.toNat) (hkLe : k.toNat ≤ 64) (htle : top.toNat ≤ 31)
    (hbmL : baseMU.length = k.toNat) (hnL : nU.length = k.toNat)
    (hfinEq : montExpBits baseMU nU (UInt64.ofBitVec n0) (UInt64.ofBitVec e) top.toNat baseMU =
      accFinalU)
    (hm0 : (array64 accPtr (u64LimbsToBv baseMU) ⋆ R_acc) m0)
    (hrBm : FrameLimbs64Readable R_acc bmPtr (u64LimbsToBv baseMU))
    (hrN : FrameLimbs64Readable R_acc nPtr (u64LimbsToBv nU))
    (hJafter : ∀ mb, (array64 accPtr (u64LimbsToBv accFinalU) ⋆ R_acc) mb → Jafter () mb) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i32]])
        (fun Js => .cons (fun p =>
          .let_ { code := .cmp .ugt i32 .bool rfl,
                  args := (Arg.var p.1, Arg.imm (0 : BitVec 32), ()) }
            fun p1 =>
          .jnz (Arg.var p1.1)
            (.let_ { code := .sub i32, args := (Arg.var p.1, Arg.imm (1 : BitVec 32), ()) }
               fun pb =>
             .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun q1 =>
             .let_ { code := .mul i64, args := (Arg.var q1.1, Arg.imm (8 : BitVec 64), ()) }
               fun q2 =>
             .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var q2.1, ()) } fun q3 =>
             .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun q4 =>
             .let_ { code := .mul i64, args := (Arg.var q4.1, Arg.imm (8 : BitVec 64), ()) }
               fun q5 =>
             .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var q5.1, ()) } fun q6 =>
             .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun q7 =>
             .let_ { code := .mul i64, args := (Arg.var q7.1, Arg.imm (8 : BitVec 64), ()) }
               fun q8 =>
             .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var q8.1, ()) } fun q9 =>
             .call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bssl_rsa_mont_mul"
               (Arg.var q3.1, Arg.var q6.1, Arg.var q9.1,
                 Arg.var (t := i64) nPtr, Arg.var (t := i64) n0, Arg.var (t := i64) k, ())
               fun _ =>
               .group (sig := [[]])
                 (fun _ => .cons (fun _ => .jump Js.1 (Arg.var pb.1, ())) .nil)
                 (fun Jif =>
                   .let_ { code := .zext 32 64, args := (Arg.var pb.1, ()) } fun s1 =>
                   .let_ { code := .lshr i64, args := (Arg.var e, Arg.var s1.1, ()) } fun s2 =>
                   .let_ { code := .and i64, args := (Arg.var s2.1, Arg.imm (1 : BitVec 64), ()) }
                     fun s3 =>
                   .let_ { code := .cmp .ne i64 .bool rfl,
                           args := (Arg.var s3.1, Arg.imm (0 : BitVec 64), ()) } fun s4 =>
                   .jnz (Arg.var s4.1)
                     (.let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun r1 =>
                      .let_ { code := .mul i64,
                              args := (Arg.var r1.1, Arg.imm (8 : BitVec 64), ()) }
                        fun r2 =>
                      .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var r2.1, ()) }
                        fun r3 =>
                      .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun r4 =>
                      .let_ { code := .mul i64,
                              args := (Arg.var r4.1, Arg.imm (8 : BitVec 64), ()) }
                        fun r5 =>
                      .let_ { code := .add i64, args := (Arg.var accPtr, Arg.var r5.1, ()) }
                        fun r6 =>
                      .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun r7 =>
                      .let_ { code := .mul i64,
                              args := (Arg.var r7.1, Arg.imm (8 : BitVec 64), ()) }
                        fun r8 =>
                      .let_ { code := .add i64, args := (Arg.var bmPtr, Arg.var r8.1, ()) }
                        fun r9 =>
                      .call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bssl_rsa_mont_mul"
                        (Arg.var r3.1, Arg.var r6.1, Arg.var r9.1,
                          Arg.var (t := i64) nPtr, Arg.var (t := i64) n0, Arg.var (t := i64) k, ())
                        fun _ => .jump Jif.1 ())
                     (.jump Jif.1 ())))
            (.jump Jafter ())) .nil)
        (fun Js => .jump Js.1 (Arg.var top, ()))) m0 := by
  have h0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  let n0U := UInt64.ofBitVec n0
  let eU := UInt64.ofBitVec e
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (bit, ()) mb =>
    ∃ curU : List UInt64,
      curU.length = k.toNat ∧ bit.toNat ≤ top.toNat ∧
      montExpBits baseMU nU n0U eU bit.toNat curU = accFinalU ∧
      (array64 accPtr (u64LimbsToBv curU) ⋆ R_acc) mb
  refine rsa_wpRoInd_loop_inv Inv (fun (bit, ()) _ => bit.toNat)
    (fun JB hJB => hJB (top, ()) m0 ⟨baseMU, hbmL, Nat.le_refl _, hfinEq, hm0⟩)
    (fun JB (bit, ()) mb ⟨curU, hcurL, hble, hexpEq, hmb⟩ ihB => ?_)
  by_cases hbitPos : 0 < bit.toNat
  · have hbit1 : (bit - 1#32).toNat = bit.toNat - 1 := by
      have h1 : (1#32 : BitVec 32) ≤ bit := by rw [BitVec.le_def]; exact hbitPos
      rw [BitVec.toNat_sub_of_le h1]; rfl
    have hbitS : bit.toNat = (bit - 1#32).toNat + 1 := by omega
    have hmbReg : (region accPtr (8 * k.toNat) ⋆ R_acc) mb := by
      have h := array64_to_region (u64LimbsToBv curU) accPtr R_acc mb
        (by rw [u64LimbsToBv_length, hcurL]; omega) hmb
      rwa [u64LimbsToBv_length, hcurL] at h
    let sqU := montMulLimbs curU curU nU n0U
    have hsqL : sqU.length = k.toNat := by
      rw [← hnL]; exact montMulLimbs_len curU curU nU n0U (by omega) (by omega)
    let nextU :=
      if ((eU >>> UInt64.ofNat (bit - 1#32).toNat) &&& 1) != 0 then
        montMulLimbs sqU baseMU nU n0U
      else sqU
    have hnextL : nextU.length = k.toNat := by
      dsimp only [nextU]; split
      · rw [← hnL]; exact montMulLimbs_len sqU baseMU nU n0U (by omega) (by omega)
      · exact hsqL
    have hnextExp : montExpBits baseMU nU n0U eU (bit - 1#32).toNat nextU = accFinalU := by
      rw [← hexpEq, hbitS]; rfl
    have hshB := bv64_shr_u32_eq e (bit - 1#32) (by omega)
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      have h0a : ∀ p : BitVec 64,
          p + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = p :=
        fun p => by rw [h0m, BitVec.add_zero]
      refine modexp_step_mul hMul hkPos hkLe hcurL hcurL hnL
        (by rw [h0a]; exact ⟨R_acc, hmb⟩) (by rw [h0a]; exact ⟨R_acc, hmb⟩)
        (by rw [h0a]; exact hmbReg) hrN fun mb1 hmb1 => by
          rw [h0a, show UInt64.ofBitVec n0 = n0U from rfl] at hmb1
          refine rsa_wpRoInd_join_group
            (fun _ mj2 => (array64 accPtr (u64LimbsToBv nextU) ⋆ R_acc) mj2)
            (fun _ _ mj2 hmj2 => ihB (bit - 1#32, ()) mj2 (by dsimp only; rw [hbit1]; omega)
              ⟨nextU, hnextL, by omega, hnextExp, hmj2⟩)
            fun Jif hJif => by
              by_cases hbitSet : ((eU >>> UInt64.ofNat (bit - 1#32).toNat) &&& 1) ≠ 0
              · have hneBv : ((e >>> ((BitVec.setWidth 64 (bit - 1#32)).toNat % 64)) &&& 1#64) ≠
                    0#64 := by
                  rw [hshB]; exact fun h => hbitSet (UInt64.eq_of_toBitVec_eq h)
                have hnextEq : nextU = montMulLimbs sqU baseMU nU n0U := by
                  dsimp only [nextU]; rw [bne_iff_ne.mpr hbitSet]; rfl
                have hmb1Reg : (region accPtr (8 * k.toNat) ⋆ R_acc) mb1 := by
                  have h := array64_to_region (u64LimbsToBv sqU) accPtr R_acc mb1
                    (by rw [u64LimbsToBv_length, hsqL]; omega) hmb1
                  rwa [u64LimbsToBv_length, hsqL] at h
                have hrBm1 : Limbs64Readable mb1 bmPtr (u64LimbsToBv baseMU) := by
                  rcases sep_iff.mp hmb1 with ⟨mA, mR, hu, hd, _, hR⟩
                  obtain ⟨R', hmR⟩ := hrBm mR hR
                  exact ⟨R' ⋆ Eq mA, by
                    have h1 : (Eq mA ⋆ (array64 bmPtr (u64LimbsToBv baseMU) ⋆ R')) mb1 :=
                      sep_iff.mpr ⟨mA, mR, hu, hd, rfl, hmR⟩
                    fperm h1⟩
                sym => fsteps_nogrp; tactic =>
                  refine modexp_step_mul hMul hkPos hkLe hsqL hbmL hnL
                    (by rw [h0a]; exact ⟨R_acc, hmb1⟩) (by rw [h0a]; exact hrBm1)
                    (by rw [h0a]; exact hmb1Reg) hrN fun mb2 hmb2 => by
                      rw [h0a, show UInt64.ofBitVec n0 = n0U from rfl, ← hnextEq] at hmb2
                      exact hJif () mb2 hmb2
              · have hbitClr : ((eU >>> UInt64.ofNat (bit - 1#32).toNat) &&& 1) = 0 :=
                  Classical.not_not.mp hbitSet
                have heqBv : ((e >>> ((BitVec.setWidth 64 (bit - 1#32)).toNat % 64)) &&& 1#64) =
                    0#64 := by
                  rw [hshB, hbitClr]; rfl
                have hnextEq : nextU = sqU := by
                  dsimp only [nextU]; rw [hbitClr]; rfl
                sym => fsteps_nogrp; tactic => rw [hnextEq]; exact hmb1
  · have hbit0 : bit.toNat = 0 := by omega
    rw [hbit0] at hexpEq
    have hcurEq : curU = accFinalU := hexpEq
    rw [hcurEq] at hmb
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hmb

/-- FrameCalc V2.9 WP proof for `bssl_rsa_mod_exp_pub`. -/
public theorem bssl_rsa_mod_exp_pub_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGe : Γ.Has "bssl_rsa_limbs_ge" bsslRsaLimbsGeSpec)
    (hN0 : Γ.Has "bssl_rsa_mont_n0" bsslRsaMontN0Spec)
    (hR2 : Γ.Has "bssl_rsa_mont_r2" bsslRsaMontR2Spec)
    (hMul : Γ.Has "bssl_rsa_mont_mul" bsslRsaMontMulSpec) :
    ∀ a m Q X, bsslRsaModExpPubSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_mod_exp_pub_body a m Q X := by
  rintro ⟨outPtr, basePtr, nPtr, e, k, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslRsaModExpPubSpec] at hspec
  by_cases hbad : outPtr = 0#64 ∨ basePtr = 0#64 ∨ nPtr = 0#64 ∨
      k.toNat < 32 ∨ k.toNat > rsaMaxLimbs
  · rw [ite_eq_left hbad] at hspec; exact modexp_null_or_k_bad hbad hspec
  rw [ite_eq_right hbad] at hspec
  have hmax64 : rsaMaxLimbs = 64 := rfl
  have hoNe : outPtr ≠ 0#64 := fun h => hbad (Or.inl h)
  have hbNe : basePtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
  have hnNe : nPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
  have hkRange : 32 ≤ k.toNat ∧ k.toNat ≤ 64 := by
    constructor
    · exact Nat.le_of_not_lt fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Nat.le_of_not_lt fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr h))))
  rcases hspec with ⟨baseLimbs, nLimbs, R, hbL, hnL, hrBase, hmOut, hrN, hBody⟩
  let baseU := bvLimbsToU64 baseLimbs
  let nU := bvLimbsToU64 nLimbs
  let eU := UInt64.ofBitVec e
  have hbUL : baseU.length = k.toNat := by simp [baseU, bvLimbsToU64_length, hbL]
  have hnUL : nU.length = k.toNat := by simp [nU, bvLimbsToU64_length, hnL]
  have hn0Lt : 0 < nLimbs.length := by omega
  have hldN0 : loadVal (roLoadMem ro.mem m) i64 (nPtr + 0#64) = some (nLimbs[0]'hn0Lt) :=
    load_u64_frame_ro 0 hn0Lt hmOut hrN
  have h0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  have hn0Eq : nU.getD 0 0 = UInt64.ofBitVec (nLimbs[0]'hn0Lt) := by
    simp [nU, bvLimbsToU64, List.getD, hn0Lt]
  unfold Func.wpRoInd bssl_rsa_mod_exp_pub_body
  sym => fsteps_nogrp; tactic =>
    refine ⟨nLimbs[0]'hn0Lt, by rwa [h0m], ?_⟩
    by_cases hEvenN : (nLimbs[0]'hn0Lt &&& 1#64) = 0#64
    · have hnone : montModExp baseU nU eU = none := by
        dsimp only [montModExp]; rw [hnUL]
        have h1 : (k.toNat == 0 || baseU.length != k.toNat) = false := by
          simp [hbUL, show k.toNat ≠ 0 by omega]
        have h2 : ((nU.getD 0 0 &&& 1) == 0) = true := by
          rw [hn0Eq]; exact beq_iff_eq.mpr (UInt64.eq_of_toBitVec_eq hEvenN)
        rw [h1, h2]; simp
      rw [hnone] at hBody; dsimp only at hBody; sym => fsteps_nogrp
    by_cases heBad : e.toNat < 3 ∨ (e &&& 1#64) = 0#64 ∨ e.toNat > 0xffffffff
    · have hnone : montModExp baseU nU eU = none := by
        dsimp only [montModExp]; rw [hnUL]
        have h1 : (k.toNat == 0 || baseU.length != k.toNat) = false := by
          simp [hbUL, show k.toNat ≠ 0 by omega]
        have h2 : ((nU.getD 0 0 &&& 1) == 0) = false := by
          rw [hn0Eq]; exact beq_eq_false_iff_ne.mpr fun h =>
            hEvenN (congrArg UInt64.toBitVec h)
        have h3 : (decide (eU < 3) || ((eU &&& 1) == 0) || decide (eU > 0xffffffff)) = true := by
          rcases heBad with h | h | h
          · simp [show eU < 3 from h]
          · simp [show (eU &&& 1) = 0 from UInt64.eq_of_toBitVec_eq h]
          · simp [show eU > 0xffffffff from h]
        rw [h1, h2, h3]; simp
      rw [hnone] at hBody; dsimp only at hBody
      by_cases he1 : e.toNat < 3
      · sym => fsteps_nogrp
      by_cases he2 : (e &&& 1#64) = 0#64
      · sym => fsteps_nogrp
      have he3 : 0xffffffff < e.toNat := by
        rcases heBad with h | h | h
        · exact absurd h he1
        · exact absurd h he2
        · exact h
      sym => fsteps_nogrp
    have heLo : ¬ (e.toNat < 3) := fun h => heBad (Or.inl h)
    have heOdd : (e &&& 1#64) ≠ 0#64 := fun h => heBad (Or.inr (Or.inl h))
    have heHi : ¬ (e.toNat > 0xffffffff) := fun h => heBad (Or.inr (Or.inr h))
    have hrNm : Limbs64Readable m nPtr nLimbs := modexp_frame_n hmOut hrN m rfl
    sym => fsteps_nogrp; tactic =>
      refine rsa_wpRoInd_call_has (hint := .auto) hGe
        (fun r m1 => r.1 = (if limbsGe baseU nU then 1#32 else 0#32) ∧ m = m1)
        (by
          dsimp only [bsslRsaLimbsGeSpec, vals, Arg.val]
          exact ⟨baseLimbs, nLimbs, hbL, hnL, hkRange.2, hrBase, hrNm, ⟨rfl, rfl⟩⟩)
        fun ⟨rcGe, ⟨⟩⟩ m1 ⟨hrcGe, hm1⟩ => by
          subst hrcGe; cases hm1
          cases hge : limbsGe baseU nU with
          | true =>
            simp only [↓reduceIte]
            have hnone : montModExp baseU nU eU = none := by
              dsimp only [montModExp]; rw [hnUL]
              have h1 : (k.toNat == 0 || baseU.length != k.toNat) = false := by
                simp [hbUL, show k.toNat ≠ 0 by omega]
              have h2 : ((nU.getD 0 0 &&& 1) == 0) = false := by
                rw [hn0Eq]; exact beq_eq_false_iff_ne.mpr fun h =>
                  hEvenN (congrArg UInt64.toBitVec h)
              have hne1 : (eU &&& 1) ≠ 0 := fun h => heOdd (congrArg UInt64.toBitVec h)
              have h3 : (decide (eU < 3) || ((eU &&& 1) == 0) ||
                  decide (eU > 0xffffffff)) = false := by
                simp [show ¬ (eU < 3) from heLo, show ¬ (eU > 0xffffffff) from heHi, hne1]
              rw [h1, h2, h3, hge]; simp
            rw [hnone] at hBody; dsimp only at hBody; sym => fsteps_nogrp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            let n0U := montN0 (nU.getD 0 0)
            let rrU := montR2ModN nU
            let baseMU := montMulLimbs baseU rrU nU n0U
            let accFinalU :=
              if eU == 65537 then montMulLimbs (montSqrN nU n0U 16 baseMU) baseMU nU n0U
              else montExpBits baseMU nU n0U eU (highestBit32Aux 31 eU) baseMU
            let oneU : List UInt64 := (1 : UInt64) :: List.replicate (k.toNat - 1) 0
            have hmontEq : montModExp baseU nU eU = some (montMulLimbs accFinalU oneU nU n0U) :=
              montModExp_some_of_guards (by omega) hbUL hnUL
                (by rw [hn0Eq]; intro h; exact hEvenN (congrArg UInt64.toBitVec h))
                heLo (fun h => heOdd (congrArg UInt64.toBitVec h)) heHi hge
            rw [hmontEq] at hBody; dsimp only at hBody
            have hrrUL : rrU.length = k.toNat := by
              rw [← hnUL]; exact montR2ModN_len nU (by omega)
            have hbmUL : baseMU.length = k.toNat := by
              rw [← hnUL]; exact montMulLimbs_len baseU rrU nU n0U (by omega) (by omega)
            have haccFL : accFinalU.length = k.toNat := by
              dsimp only [accFinalU]; split
              · rw [← hnUL]; exact montMulLimbs_len _ baseMU nU n0U (by omega) (by omega)
              · rw [← hnUL]; exact montExpBits_len baseMU nU n0U eU (by omega) (by omega) _ _
                  (by omega)
            have honeUL : oneU.length = k.toNat := by simp [oneU]; omega
            sym => fsteps_nogrp; tactic =>
              rename_i rrPtr rrBs _ hrrBsL _ mR1 hmR1 _ _
              refine wpRoInd_zero_init_loop (by decide) hrrBsL
                (by rw [bytes_eq_eq_At] at hmR1; fperm hmR1) fun mR2 hmR2 _ => ?_
              have hmR2r : (region rrPtr 512 ⋆ Eq m) mR2 :=
                eq_At_to_region_sep (List.length_replicate ..) hmR2
              sym => fstep; tactic =>
                rename_i bmPtr bmBs _ hbmBsL _ mB1 hmB1 _ _
                refine wpRoInd_zero_init_loop (by decide) hbmBsL
                  (by rw [bytes_eq_eq_At] at hmB1; fperm hmB1) fun mB2 hmB2 _ => ?_
                have hmB2r : (region bmPtr 512 ⋆ region rrPtr 512 ⋆ Eq m) mB2 := by
                  have h1 := eq_At_to_region_sep (List.length_replicate ..) hmB2
                  have h2 := modexp_sep_subst_eq_l (by fperm h1) hmR2r
                  fperm h2
                sym => fstep; tactic =>
                  rename_i accPtr accBs _ haccBsL _ mA1 hmA1 _ _
                  refine wpRoInd_zero_init_loop (by decide) haccBsL
                    (by rw [bytes_eq_eq_At] at hmA1; fperm hmA1) fun mA2 hmA2 _ => ?_
                  have hmA2r : (region accPtr 512 ⋆ region bmPtr 512 ⋆
                      region rrPtr 512 ⋆ Eq m) mA2 := by
                    have h1 := eq_At_to_region_sep (List.length_replicate ..) hmA2
                    have h2 := modexp_sep_subst_eq_l (by fperm h1) hmB2r
                    fperm h2
                  rw [modexp_split512 accPtr k.toNat hkRange.2,
                    modexp_split512 bmPtr k.toNat hkRange.2,
                    modexp_split512 rrPtr k.toNat hkRange.2] at hmA2r
                  let Rtail : Mem 64 → Prop :=
                    region (rrPtr + BitVec.ofNat 64 (8 * k.toNat)) (512 - 8 * k.toNat) ⋆
                    region (bmPtr + BitVec.ofNat 64 (8 * k.toNat)) (512 - 8 * k.toNat) ⋆
                    region (accPtr + BitVec.ofNat 64 (8 * k.toNat)) (512 - 8 * k.toNat)
                  have hldN0A : loadVal (roLoadMem ro.mem mA2) i64 (nPtr + 0#64) =
                      some (nLimbs[0]'hn0Lt) :=
                    load_u64_readable_ro 0 hn0Lt
                      (modexp_readable_of_sep_eq (by fperm hmA2r : (_ ⋆ Eq m) mA2) hrNm)
                  have hrN_m : FrameLimbs64Readable (Eq m) nPtr (u64LimbsToBv nU) := by
                    have h := modexp_frame_n hmOut hrN
                    rwa [show u64LimbsToBv nU = nLimbs from u64LimbsToBv_bvLimbsToU64 nLimbs]
                  sym => fsteps_nogrp; tactic =>
                    refine ⟨nLimbs[0]'hn0Lt, by rwa [h0m], ?_⟩
                    refine rsa_wpRoInd_call_has (hint := .auto) hN0
                      (fun r m3 => r.1 = n0U.toBitVec ∧ mA2 = m3)
                      (by
                        dsimp only [bsslRsaMontN0Spec, vals, Arg.val, n0U]
                        rw [hn0Eq]; exact ⟨rfl, rfl⟩)
                      fun ⟨n0Bv, ⟨⟩⟩ m3 ⟨hn0Bv, hm3⟩ => by
                        subst hn0Bv; cases hm3
                        let Rr2 := region bmPtr (8 * k.toNat) ⋆ region accPtr (8 * k.toNat) ⋆
                          Rtail ⋆ Eq m
                        sym => fsteps_nogrp; tactic =>
                          refine rsa_wpRoInd_call_has (hint := .auto) hR2
                            (fun _ m4 => (array64 rrPtr (u64LimbsToBv rrU) ⋆ Rr2) m4)
                            (by
                              dsimp only [bsslRsaMontR2Spec, vals, Arg.val, lift2]
                              rw [h0m, BitVec.add_zero]
                              refine ⟨nLimbs, Rr2, hnL, hkRange.2,
                                by dsimp only [Rr2, Rtail]; fperm hmA2r,
                                modexp_frame_extend (modexp_frame_n hmOut hrN), fun _ h => h⟩)
                            fun _ m4 hm4 => by
                              let Rbm := array64 rrPtr (u64LimbsToBv rrU) ⋆
                                region accPtr (8 * k.toNat) ⋆ Rtail ⋆ Eq m
                              sym => fsteps_nogrp; tactic =>
                                rw [h0m, BitVec.add_zero, BitVec.add_zero]
                                refine modexp_step_mul hMul (by omega) hkRange.2 hbUL hrrUL hnUL
                                  (by
                                    rw [show u64LimbsToBv baseU = baseLimbs from
                                      u64LimbsToBv_bvLimbsToU64 baseLimbs]
                                    exact modexp_readable_of_sep_eq
                                      (by dsimp only [Rr2] at hm4; fperm hm4 : (_ ⋆ Eq m) m4)
                                      hrBase)
                                  ⟨Rr2, hm4⟩
                                  (by dsimp only [Rbm, Rr2] at hm4 ⊢; fperm hm4)
                                  (modexp_frame_extend hrN_m) fun m5 hm5 => by
                                    rw [show UInt64.ofBitVec n0U.toBitVec = n0U from rfl] at hm5
                                    let Racc := array64 bmPtr (u64LimbsToBv baseMU) ⋆
                                      array64 rrPtr (u64LimbsToBv rrU) ⋆ Rtail ⋆ Eq m
                                    obtain ⟨initAcc, hiaL, hm5Acc⟩ := region_to_array64 k.toNat
                                      accPtr Racc m5 (by omega)
                                      (by dsimp only [Racc, Rbm] at hm5 ⊢; fperm hm5)
                                    let bmBv := u64LimbsToBv baseMU
                                    have hbmBvL : bmBv.length = k.toNat := by
                                      rw [u64LimbsToBv_length, hbmUL]
                                    have hrBm_Racc : FrameLimbs64Readable Racc bmPtr bmBv :=
                                      fun mr hmr =>
                                        ⟨array64 rrPtr (u64LimbsToBv rrU) ⋆ Rtail ⋆ Eq m,
                                          by dsimp only [Racc, bmBv] at hmr ⊢; fperm hmr⟩
                                    have hrN_Racc : FrameLimbs64Readable Racc nPtr
                                        (u64LimbsToBv nU) := modexp_frame_extend hrN_m
                                    refine modexp_copy_loop_wp hkRange.2 hbmBvL hiaL hm5Acc
                                      hrBm_Racc fun ml hmlC => ?_
                                    refine rsa_wpRoInd_join_group
                                      (fun _ mj =>
                                        (array64 accPtr (u64LimbsToBv accFinalU) ⋆ Racc) mj)
                                      (fun _ _ mj hmj => ?_) (fun Jafter hJafter => ?_)
                                    · -- Join body: zero rr[0..k), rr[0]=1, mont_mul, unwind
                                      let Rrr := array64 accPtr (u64LimbsToBv accFinalU) ⋆
                                        array64 bmPtr bmBv ⋆ Rtail ⋆ Eq m
                                      have hrrBvL : (u64LimbsToBv rrU).length = k.toNat := by
                                        rw [u64LimbsToBv_length, hrrUL]
                                      refine modexp_zero_loop_wp hkRange.2 hrrBvL
                                        (by dsimp only [Rrr, Racc, bmBv] at hmj ⊢; fperm hmj)
                                        fun mz hmz => ?_
                                      have hset0 : (List.replicate k.toNat 0#64).set 0 1#64 =
                                          u64LimbsToBv oneU := by
                                        cases hkEq : k.toNat with
                                        | zero => omega
                                        | succ k' =>
                                          simp [oneU, u64LimbsToBv, List.replicate_succ,
                                            show k.toNat - 1 = k' by omega]
                                      sym => fsteps_nogrp; tactic =>
                                        rename_i m1z pk pk_h _ hm1z
                                        have hpk1 : pk = u64LimbsToBv oneU := by
                                          rw [pk_h]; simpa only [BitVec.toNat_ofNat,
                                            Nat.zero_mod, Nat.zero_div] using hset0
                                        rw [hpk1] at hm1z
                                        let Rfin := array64 rrPtr (u64LimbsToBv oneU) ⋆
                                          array64 accPtr (u64LimbsToBv accFinalU) ⋆
                                          array64 bmPtr bmBv ⋆ Rtail ⋆ R
                                        have hm1zOut : (region outPtr (8 * k.toNat) ⋆
                                            Rfin) m1z := by
                                          have h1 := modexp_sep_subst_eq_l
                                            (by fperm hm1z :
                                              (Eq m ⋆ (array64 rrPtr (u64LimbsToBv oneU) ⋆
                                                array64 accPtr (u64LimbsToBv accFinalU) ⋆
                                                array64 bmPtr bmBv ⋆ Rtail)) m1z) hmOut
                                          dsimp only [Rfin]; fperm h1
                                        have hrN_fin : FrameLimbs64Readable Rfin nPtr
                                            (u64LimbsToBv nU) :=
                                          modexp_frame_extend (by
                                            rwa [show u64LimbsToBv nU = nLimbs from
                                              u64LimbsToBv_bvLimbsToU64 nLimbs])
                                        have h0a : ∀ p : BitVec 64,
                                            p + BitVec.signExtend 64 (0 : BitVec 32) *
                                              (8 : BitVec 64) = p :=
                                          fun p => by rw [h0m, BitVec.add_zero]
                                        refine modexp_step_mul hMul (by omega) hkRange.2
                                          haccFL honeUL hnUL
                                          (by rw [h0a]; exact ⟨region outPtr (8 * k.toNat) ⋆
                                            array64 rrPtr (u64LimbsToBv oneU) ⋆
                                            array64 bmPtr bmBv ⋆ Rtail ⋆ R,
                                            by dsimp only [Rfin] at hm1zOut; fperm hm1zOut⟩)
                                          (by rw [h0a]; exact ⟨region outPtr (8 * k.toNat) ⋆
                                            array64 accPtr (u64LimbsToBv accFinalU) ⋆
                                            array64 bmPtr bmBv ⋆ Rtail ⋆ R,
                                            by dsimp only [Rfin] at hm1zOut; fperm hm1zOut⟩)
                                          hm1zOut hrN_fin fun mFin hmFin => by
                                            rw [show UInt64.ofBitVec n0U.toBitVec = n0U
                                              from rfl] at hmFin
                                            obtain ⟨mA, mB, mOut, hA, hB, hRr, hOut⟩ :=
                                              modexp_reclaim3 hkRange.2
                                                (by rw [u64LimbsToBv_length, honeUL]) hbmBvL
                                                (by rw [u64LimbsToBv_length, haccFL])
                                                (by dsimp only [Rfin, Rtail] at hmFin; fperm hmFin)
                                            sym => fsteps_nogrp; tactic =>
                                              refine ⟨mA, hA, ?_⟩
                                              sym => fsteps_nogrp; tactic =>
                                                refine ⟨mB, hB, ?_⟩
                                                sym => fsteps_nogrp; tactic =>
                                                  refine ⟨mOut, hRr, ?_⟩
                                                  sym => fsteps_nogrp; tactic => exact hOut
                                    · -- Entry: e == 65537 fast path vs general path
                                      by_cases he65 : e = 65537#64
                                      · have heU65 : (eU == 65537) = true := by
                                          dsimp only [eU]; rw [he65]; rfl
                                        have hacc65 : accFinalU =
                                            montMulLimbs (montSqrN nU n0U 16 baseMU) baseMU
                                              nU n0U := by
                                          simp only [accFinalU, heU65, ↓reduceIte]
                                        sym => fsteps_nogrp; tactic =>
                                          refine modexp_sqr16_loop_wp hMul (by omega) hkRange.2
                                            hbmUL hnUL hmlC hrN_Racc fun ms hms => ?_
                                          rw [show UInt64.ofBitVec n0U.toBitVec = n0U
                                            from rfl] at hms
                                          let s16 := montSqrN nU n0U 16 baseMU
                                          have hs16L : s16.length = k.toNat := by
                                            rw [← hnUL]
                                            exact montSqrN_len nU n0U (by omega) 16 baseMU
                                              (by omega)
                                          have hmsReg : (region accPtr (8 * k.toNat) ⋆ Racc) ms :=
                                            by
                                              have h := array64_to_region (u64LimbsToBv s16) accPtr
                                                Racc ms (by rw [u64LimbsToBv_length, hs16L]; omega)
                                                hms
                                              rwa [u64LimbsToBv_length, hs16L] at h
                                          sym => fsteps_nogrp; tactic =>
                                            have h0a : ∀ p : BitVec 64,
                                                p + BitVec.signExtend 64 (0 : BitVec 32) *
                                                  (8 : BitVec 64) = p :=
                                              fun p => by rw [h0m, BitVec.add_zero]
                                            refine modexp_step_mul hMul (by omega) hkRange.2
                                              hs16L hbmUL hnUL
                                              (by rw [h0a]; exact ⟨Racc, hms⟩)
                                              (by rw [h0a]; exact ⟨array64 accPtr
                                                (u64LimbsToBv s16) ⋆
                                                array64 rrPtr (u64LimbsToBv rrU) ⋆ Rtail ⋆ Eq m,
                                                by dsimp only [Racc] at hms; fperm hms⟩)
                                              (by rw [h0a]; exact hmsReg) hrN_Racc fun ms' hms' =>
                                              by
                                                rw [h0a, show UInt64.ofBitVec n0U.toBitVec = n0U
                                                  from rfl, ← hacc65] at hms'
                                                exact hJafter () ms' hms'
                                      · have heU65 : (eU == 65537) = false :=
                                          beq_eq_false_iff_ne.mpr fun h =>
                                            he65 (congrArg UInt64.toBitVec h)
                                        have haccGen : accFinalU = montExpBits baseMU nU n0U eU
                                            (highestBit32Aux 31 eU) baseMU := by
                                          simp only [accFinalU, heU65, Bool.false_eq_true,
                                            ↓reduceIte]
                                        sym => fsteps_nogrp; tactic =>
                                          let InvT : Tup Val [i32] → Mem 64 → Prop :=
                                            fun (top, ()) mt =>
                                              top.toNat ≤ 31 ∧
                                              highestBit32Aux top.toNat eU =
                                                highestBit32Aux 31 eU ∧ ml = mt
                                          refine rsa_wpRoInd_loop_inv InvT
                                            (fun (top, ()) _ => top.toNat)
                                            (fun JT hJT => hJT (31#32, ()) ml
                                              ⟨by decide, rfl, rfl⟩)
                                            (fun JT (top, ()) mt ⟨htle, hhb, hmt⟩ ihT => ?_)
                                          cases hmt; dsimp only [Blocks.get]
                                          have hshEq := bv64_shr_u32_eq e top htle
                                          refine rsa_wpRoInd_join_group
                                            (fun _ mj => top.toNat = highestBit32Aux 31 eU ∧
                                              ml = mj)
                                            (fun _ _ mj ⟨htopEq, hmj⟩ => by
                                              cases hmj; dsimp only [Blocks.get]
                                              exact modexp_general_bit_loop_wp hMul (by omega)
                                                hkRange.2 htle hbmUL hnUL
                                                (by rw [show UInt64.ofBitVec n0U.toBitVec = n0U
                                                  from rfl, htopEq, haccGen])
                                                hmlC hrBm_Racc hrN_Racc fun mb hmb =>
                                                  hJafter () mb hmb)
                                            fun JdoneT hJdoneT => by
                                              by_cases ht0 : top.toNat = 0
                                              · have hhb0 : top.toNat = highestBit32Aux 31 eU := by
                                                  rw [← hhb, ht0]; rfl
                                                sym => fsteps_nogrp; tactic => exact ⟨hhb0, rfl⟩
                                              · have htPos : 0 < top.toNat := by omega
                                                have ht1 : (top - (1 : BitVec 32)).toNat =
                                                    top.toNat - 1 := by
                                                  have h1 : (1 : BitVec 32) ≤ top := by
                                                    rw [BitVec.le_def]; exact htPos
                                                  rw [BitVec.toNat_sub_of_le h1]; rfl
                                                have htS : top.toNat =
                                                    (top - (1 : BitVec 32)).toNat + 1 := by omega
                                                by_cases hbit0 :
                                                    ((eU >>> UInt64.ofNat top.toNat) &&& 1) = 0
                                                · have heqBv :
                                                      ((e >>> ((BitVec.setWidth 64 top).toNat %
                                                        64)) &&& 1#64) = 0#64 := by
                                                    rw [hshEq, hbit0]; rfl
                                                  have hhbNext : highestBit32Aux
                                                      (top - (1 : BitVec 32)).toNat eU =
                                                      highestBit32Aux 31 eU := by
                                                    rw [← hhb, htS]; dsimp only [highestBit32Aux]
                                                    rw [← htS, hbit0]; rfl
                                                  sym =>
                                                    fsteps_nogrp
                                                    tactic => rw [ht1]; omega
                                                    tactic =>
                                                      exact ⟨by rw [ht1]; omega, hhbNext, rfl⟩
                                                · have hneBv :
                                                      ((e >>> ((BitVec.setWidth 64 top).toNat %
                                                        64)) &&& 1#64) ≠ 0#64 := by
                                                    rw [hshEq]
                                                    exact fun h =>
                                                      hbit0 (UInt64.eq_of_toBitVec_eq h)
                                                  have hhbDone : top.toNat =
                                                      highestBit32Aux 31 eU := by
                                                    rw [← hhb, htS]; dsimp only [highestBit32Aux]
                                                    rw [← htS, bne_iff_ne.mpr hbit0]
                                                    simp only [↓reduceIte]
                                                  sym => fsteps_nogrp; tactic =>
                                                    exact ⟨hhbDone, rfl⟩

#assert_std3 bssl_rsa_mod_exp_pub_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
