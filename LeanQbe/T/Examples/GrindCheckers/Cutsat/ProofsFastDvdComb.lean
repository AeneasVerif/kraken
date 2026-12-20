/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastFarkas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# FrameCalc WP Proof for `lia_dvdcomb_fast` (`GrindCheckers.Cutsat.ProofsFastDvdComb`)

Complete FrameCalc WP soundness proof (`set_option framecalc.check true`, `<= std3`) for Mode 0
divisibility combination (`OP_DVD_COMB`: `lia_dvdcomb_fast`), unified onto `RuleSemantics`
(`GrindScalarCoeff.i64`, `dvdcomb_weight_step_holds`, `dvdcomb_rule_holds`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, Separation & Head-Only Stepping Helpers -/

private theorem add2_succ (a v : Nat) : a + 2 + (v + 1) = a + 3 + v := by
  rw [Nat.add_assoc, Nat.add_comm v 1, ← Nat.add_assoc, ← Nat.add_assoc]

private theorem mul3_succ_add (a j : Nat) : a + 3 * j + 3 = a + 3 * (j + 1) := by
  rw [Nat.mul_succ, Nat.add_assoc]

private theorem lt_add3_0 {x l : Nat} (h : x + 3 ≤ l) : x < l :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h

private theorem lt_add3_1 {x l : Nat} (h : x + 3 ≤ l) : x + 1 < l :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) x) h

private theorem lt_add3_2 {x l : Nat} (h : x + 3 ≤ l) : x + 2 < l :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) x) h

private theorem lt_pow64_add_of_lt58 {x k : Nat} (hx : x < 2 ^ 58) (hk : k ≤ 3) :
    x + k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hx) hk) (by decide)

private theorem lt_pow64_off3k {off k : Nat} (ho : off < 2 ^ 58) (hk : k ≤ 0x0fffffff) :
    off + 3 + 3 * k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add_right (Nat.le_of_lt ho) 3) (Nat.mul_le_mul_left 3 hk))
    (by decide)

private theorem bv64_mul_eq_of_umulw {a b c d : BitVec 64}
    (hlo : a * b = c * d)
    (hhi : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) =
      BitVec.ofNat 64 (c.toNat * d.toNat / 2 ^ 64)) :
    (a.toNat : Int) * Int.ofNat b.toNat = (c.toNat : Int) * (d.toNat : Int) := by
  have hloN : (a.toNat * b.toNat) % 2 ^ 64 = (c.toNat * d.toNat) % 2 ^ 64 := by
    have h := congrArg BitVec.toNat hlo; rwa [BitVec.toNat_mul, BitVec.toNat_mul] at h
  have hhiN : a.toNat * b.toNat / 2 ^ 64 = c.toNat * d.toNat / 2 ^ 64 := by
    have h := congrArg BitVec.toNat hhi
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a.isLt b.isLt)),
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' c.isLt d.isLt))] at h
    exact h
  have hnat : a.toNat * b.toNat = c.toNat * d.toNat := by
    rw [← Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64),
      ← Nat.div_add_mod (c.toNat * d.toNat) (2 ^ 64), hhiN, hloN]
  change (a.toNat : Int) * (b.toNat : Int) = (c.toNat : Int) * (d.toNat : Int)
  rw [← Int.natCast_mul, ← Int.natCast_mul, hnat]

private theorem rflag_ite_eq {rflag : BitVec 64} {a b c : Int}
    (h : (rflag ≠ 0#64 → a = b) ∧ (rflag = 0#64 → a = c)) :
    a = if decide (rflag ≠ 0#64) = true then b else c := by
  by_cases hrf : rflag = 0#64
  · rw [decide_eq_false (fun hne => hne hrf)]; exact h.2 hrf
  · rw [decide_eq_true hrf]; exact h.1 hrf

private theorem decodeFastFact_coeff_eq (fs : List (BitVec 64)) (nVars stride idx v : Nat)
    (hv : v < nVars) :
    (decodeFastFact fs nVars stride idx).coeffs.getD v 0 =
      (fs.getD (idx * stride + 3 + v) 0#64).toInt := by
  unfold decodeFastFact; dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl

private theorem sep4_34 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ D ⋆ (A ⋆ B ⋆ R)) m := by fperm h

private theorem sep4_34_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := by fperm h

private theorem wp_step_umulw64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val,
      BitVec.ofNat 64 (a.val.toNat * b.val.toNat / 2 ^ 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.umulw 64) (a, b, ())) k) m := by
  rw [wp_let_umulw_eq]; exact hk

private theorem wp_load_getD {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont [i64]}
    (ha : base + k.val * 8#64 = base + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hc : wp Γ Q X (cont (xs.getD idx 0#64)) m) :
    wp Γ Q X (.let_ (opMul k (.imm 8#64)) fun p1 =>
      .let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
      .load i64 (.var p2.fst) cont) m :=
  Common.wp_step_mul_i64 (Common.wp_step_add_i64
    (wp_load_array64 ha hi hm (getD0_eq_getElem xs idx hi ▸ hc)))

private theorem wp_load_imm_getD {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} (idx : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]}
    (hi : idx < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hc : wp Γ Q X (cont (xs.getD idx 0#64)) m) :
    wp Γ Q X (.let_ (opMul (.imm (BitVec.ofNat 64 idx)) (.imm 8#64)) fun p1 =>
      .let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
      .load i64 (.var p2.fst) cont) m :=
  wp_load_getD idx (Common.addr_mul8_imm base idx) hi hm hc

private theorem wp_load_var_getD {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base idxBv : BitVec 64} {idx : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont [i64]}
    (hidx : idxBv.toNat = idx) (hi : idx < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hc : wp Γ Q X (cont (xs.getD idx 0#64)) m) :
    wp Γ Q X (.let_ (opMul (.var idxBv) (.imm 8#64)) fun p1 =>
      .let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
      .load i64 (.var p2.fst) cont) m :=
  wp_load_getD idx (addr_mul8 base idxBv idx hidx) hi hm hc

private theorem wp_load_add_getD {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base idxBv : BitVec 64} {idx k : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont [i64]}
    (hidx : idxBv.toNat = idx) (hlt : idx + k < 2 ^ 64) (hi : idx + k < xs.length)
    (hm : (array64 base xs ⋆ R) m)
    (hc : wp Γ Q X (cont (xs.getD (idx + k) 0#64)) m) :
    wp Γ Q X (.let_ (opAdd (.var idxBv) (.imm (BitVec.ofNat 64 k))) fun p0 =>
      .let_ (opMul (.var p0.fst) (.imm 8#64)) fun p1 =>
      .let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
      .load i64 (.var p2.fst) cont) m :=
  Common.wp_step_add_i64 (wp_load_var_getD
    ((bv64_add_k_toNat idxBv k (hidx ▸ hlt)).trans (congrArg (· + k) hidx)) hi hm hc)

private theorem wp_jnz_uge_add_ugt {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b off cw : BitVec 64} {cont : Expr Val Cont [i64]}
    (hFail : Q (0#64, ()) m)
    (hOk : a.toNat < b.toNat → (off + 3#64).toNat ≤ cw.toNat → wp Γ Q X cont m) :
    wp Γ Q X
      (.let_ (opCmp .uge (.var a) (.var b)) fun c0 => .jnz (.var c0.fst) eDivRet0
       (.let_ (opAdd (.var off) (.imm 3)) fun o3 =>
        .let_ (opCmp .ugt (.var o3.fst) (.var cw)) fun c1 =>
        .jnz (.var c1.fst) eDivRet0 cont)) m :=
  Common.wp_jnz_uge (fun _ => hFail) fun h1 =>
    Common.wp_step_add_i64 (Common.wp_jnz_ugt (fun _ => hFail) fun h2 => hOk h1 h2)

private theorem wp_jnz_hdr4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {dNew k off3 cw : BitVec 64} {cont : Expr Val Cont [i64]}
    (hFail : Q (0#64, ()) m)
    (hOk : dNew ≠ 0#64 → k.toNat ≤ 0x0fffffff →
      (off3 + 3#64 * k).toNat ≤ cw.toNat → wp Γ Q X cont m) :
    wp Γ Q X
      (.let_ (opCmp .eq (.var dNew) (.imm 0)) fun c2 => .jnz (.var c2.fst) eDivRet0
       (.let_ (opCmp .eq (.var k) (.imm 0)) fun c3 => .jnz (.var c3.fst) eDivRet0
        (.let_ (opCmp .ugt (.var k) (.imm 0x0fffffff#64)) fun c4 => .jnz (.var c4.fst) eDivRet0
         (.let_ (opMul (.imm 3) (.var k)) fun tk =>
          .let_ (opAdd (.var off3) (.var tk.fst)) fun oend =>
          .let_ (opCmp .ugt (.var oend.fst) (.var cw)) fun c5 =>
          .jnz (.var c5.fst) eDivRet0 cont)))) m :=
  Common.wp_jnz_eq (fun _ => hFail) fun h1 =>
    Common.wp_jnz_eq (fun _ => hFail) fun _ =>
    Common.wp_jnz_ugt (fun _ => hFail) fun h3 =>
    Common.wp_step_mul_i64 <| Common.wp_step_add_i64 <|
    Common.wp_jnz_ugt (fun _ => hFail) fun h4 => hOk h1 h3 h4

private theorem wp_jnz_uge_eq {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b w c : BitVec 64} {cont : Expr Val Cont [i64]}
    (hFail : Q (0#64, ()) m)
    (hOk : a.toNat < b.toNat → w ≠ c → wp Γ Q X cont m) :
    wp Γ Q X
      (.let_ (opCmp .uge (.var a) (.var b)) fun p1 => .jnz (.var p1.fst) eDivRet0
       (.let_ (opCmp .eq (.var w) (.imm c)) fun p2 => .jnz (.var p2.fst) eDivRet0 cont)) m :=
  Common.wp_jnz_uge (fun _ => hFail) fun h1 =>
    Common.wp_jnz_eq (fun _ => hFail) fun h2 => hOk h1 h2

/-! ## 2. `lia_dvdcomb_fast_wp` -/

private theorem dvdcomb_accum_step_holds (ctx : Context) (f : Fact) (w dNew q : BitVec 64)
    (accOld : Int) (hfHolds : f.holds ctx) (hwNe : w ≠ 0x8000000000000000#64)
    (hok : (f.kind = 2 ∧
            (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
             (wmag.toNat : Int) * f.div = (q.toNat : Int) * (dNew.toNat : Int))) ∨
           f.kind = 1)
    (hInv : Int.ofNat dNew.toNat ∣ accOld) :
    Int.ofNat dNew.toNat ∣ accOld + w.toInt * f.eval ctx :=
  GrindScalarCoeff.dvdcomb_weight_step_holds ctx f w.toInt (Int.ofNat dNew.toNat) accOld hfHolds
    (hok.imp (fun ⟨hfk2, hmul⟩ => ⟨hfk2, by
      have ⟨hfPos, _⟩ : 0 < f.div ∧ f.div ∣ f.eval ctx := by
        unfold Fact.holds at hfHolds; rw [hfk2] at hfHolds; exact hfHolds
      have ⟨_, hwInt⟩ := bv64_toSignedInt w hwNe
      have hfdEq : f.div = (f.div.toNat : Int) :=
        (Int.toNat_of_nonneg (Int.le_of_lt hfPos)).symm
      rw [hwInt, hfdEq]
      exact signedInt_dvd_mul_of_mag_eq _ (Int.ofNat.inj (by
        change ((if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w).toNat * f.div.toNat : Nat) =
          ((q.toNat * dNew.toNat : Nat) : Int)
        rw [Int.natCast_mul, Int.natCast_mul, ← hfdEq]; exact hmul))⟩) id)
    hInv

/-- WP soundness of `lia_dvdcomb_fast`. -/
public theorem lia_dvdcomb_fast_wp (Γ : Env)
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec) :
    ∀ xs m Q X, liaStepFastAccSpec xs m Q X → Func.wp Γ lia_dvdcomb_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, ⟨⟩⟩ m Q X hPre
  rcases hPre with ⟨cs, ms, fs, as, R, hcw, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos,
    hnfLe, hstrEq, hfsLen, hasLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have hFail0 : ∀ (fs' as' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' as' m' hfl hal hm' =>
      hQ 0#64 ms fs' as' m' (Or.inl rfl) hmsLen hfl hal hm' (fun h => absurd h (by decide))
  have hFailInit : Q (0#64, ()) m := hFail0 fs as m rfl rfl hm
  have hmMeta := Common.sep4_2 hm
  have hmCert := Common.sep4_1 hm
  dsimp only [Func.wp, lia_dvdcomb_fast_body]
  refine wp_load_imm_getD 0 (hmsLen ▸ by decide) hmMeta <|
    wp_load_imm_getD 1 (hmsLen ▸ by decide) hmMeta <|
    wp_load_imm_getD 2 (hmsLen ▸ by decide) hmMeta <|
    wp_load_imm_getD 5 (hmsLen ▸ by decide) hmMeta <|
    wp_load_imm_getD 6 (hmsLen ▸ by decide) hmMeta <|
    wp_jnz_uge_add_ugt hFailInit fun hnfLt hoff3Bv => ?_
  have hlt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  have hoff3Eq : (ms.getD 6 0#64 + 3#64).toNat = off0 + 3 :=
    bv64_add_k_toNat _ 3 (lt_pow64_add_of_lt58 hlt58 (Nat.le_refl 3))
  have hoff3 : off0 + 3 ≤ cs.length := hcw ▸ hoff3Eq ▸ hoff3Bv
  refine wp_load_var_getD rfl (lt_add3_0 hoff3) hmCert <|
    wp_load_add_getD rfl (lt_pow64_add_of_lt58 hlt58 (by decide)) (lt_add3_1 hoff3) hmCert <|
    wp_load_add_getD rfl (lt_pow64_add_of_lt58 hlt58 (by decide)) (lt_add3_2 hoff3) hmCert <|
    Common.wp_step_add_i64 <|
    wp_jnz_hdr4 hFailInit fun hdNewNe hkMax hoffEndBv =>
    Common.wp_step_add_i64 ?_
  let dNew := cs.getD off0 0#64
  let rflag := cs.getD (off0 + 1) 0#64
  let k := cs.getD (off0 + 2) 0#64
  have hdNewPos : 0 < dNew.toNat := bv64_pos_of_ne0 hdNewNe
  have h3k : (3#64 * k).toNat = 3 * k.toNat :=
    bv64_mul_toNat 3#64 k (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hkMax) (by decide))
  have hoffEndEq : (ms.getD 6 0#64 + 3#64 + 3#64 * k).toNat = off0 + 3 + 3 * k.toNat := by
    rw [bv64_add_toNat _ _ (by rw [hoff3Eq, h3k]; exact lt_pow64_off3k hlt58 hkMax), hoff3Eq, h3k]
  have hoffEnd : off0 + 3 + 3 * k.toNat ≤ cs.length := hcw ▸ hoffEndEq ▸ hoffEndBv
  let nslotsBv := ms.getD 0 0#64 + 1#64
  have hnslots : nslotsBv.toNat = nVars + 1 :=
    bv64_add1_toNat _ (Nat.lt_of_le_of_lt (Nat.add_le_add_right hnvLe 1) (by decide))
  have hfsMax : fs.length < 2 ^ 64 :=
    hfsLen ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul hmfLe (hstrEq ▸ Nat.add_le_add_right hnvLe 3))
      (by decide)
  refine acc128_zero_loop (acc := acc) (m := m) (nslotsBv := nslotsBv)
    (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ R)
    hnvLe hasLen hnslots (Common.sep4_4 hm) ?_
  intro asZ mZ hasZLen hmZ0 hz0
  have hmZ := Common.sep4_4_back hmZ0
  have hEval0 : ∀ ctx, acc128Eval ctx asZ nVars = 0 := fun ctx => acc128Eval_zero ctx asZ nVars hz0
  let I_j : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨offJ, j, ()⟩ mJ =>
    ∃ asJ : List (BitVec 64), asJ.length = as.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asJ ⋆ R) mJ ∧
      j.toNat ≤ k.toNat ∧ offJ.toNat = off0 + 3 + 3 * j.toNat ∧
      ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
        Int.ofNat dNew.toNat ∣ acc128Eval ctx asJ nVars
  refine wp_while_record_mem id (fun p => k.toNat - p.2.1.toNat) I_j
    (fun Jj hJj => hJj (ms.getD 6 0#64 + 3#64, 0#64, ()) mZ
      ⟨asZ, hasZLen, hmZ, Nat.zero_le _, hoff3Eq.trans (Nat.add_zero _).symm,
        fun ctx _ => by rw [hEval0 ctx]; exact Int.dvd_zero _⟩) ?_
  rintro Jj ⟨offJ, j, ⟨⟩⟩ mJ ⟨asJ, hasJLen, hmJ, hjLe, hoffJ, hInvJ⟩ hJRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hjLt => ?_) (fun hjGe => ?_)
  · have hoffBnd : offJ.toNat + 3 ≤ cs.length :=
      hoffJ.symm ▸ (mul3_succ_add (off0 + 3) j.toNat).symm ▸
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hjLt) (off0 + 3)) hoffEnd
    have hoff58 : offJ.toNat < 2 ^ 58 := Nat.lt_trans (lt_add3_0 hoffBnd) hcsLt
    have hFailJ : Q (0#64, ()) mJ := hFail0 fs asJ mJ rfl hasJLen hmJ
    have hmCertJ := Common.sep4_1 hmJ
    refine wp_load_var_getD rfl (lt_add3_0 hoffBnd) hmCertJ <|
      wp_load_add_getD rfl (lt_pow64_add_of_lt58 hoff58 (by decide)) (lt_add3_1 hoffBnd) hmCertJ <|
      wp_load_add_getD rfl (lt_pow64_add_of_lt58 hoff58 (by decide)) (lt_add3_2 hoffBnd) hmCertJ <|
      Common.wp_step_add_i64 <|
      wp_jnz_uge_eq hFailJ fun hidLt hwNe => ?_
    let fid := cs.getD offJ.toNat 0#64
    let w := cs.getD (offJ.toNat + 1) 0#64
    let q := cs.getD (offJ.toNat + 2) 0#64
    obtain ⟨hfbaseEq, hfbaseBnd, _, _, _⟩ := fast_slot_mul_props fid (ms.getD 5 0#64) nVars
      fid.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq (Nat.lt_of_lt_of_le hidLt hnfLe)
      hfsLen rfl rfl
    have hstr3 : 3 ≤ stride := by
      change 3 ≤ (ms.getD 5 0#64).toNat; rw [hstrEq]; exact Nat.le_add_left 3 _
    have hfb3 : fid.toNat * stride + 3 ≤ fs.length :=
      Nat.le_trans (Nat.add_le_add_left hstr3 _) hfbaseBnd
    have hmFacts := Common.sep4_3 hmJ
    refine Common.wp_step_mul_i64 <| wp_load_var_getD hfbaseEq (lt_add3_0 hfb3) hmFacts ?_
    refine Common.gc_wp_join_tup _ _ (fun _ m2 => mJ = m2 ∧
      (((decodeFastFact fs nVars stride fid.toNat).kind = 2 ∧
        (let wmag := if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w
         (wmag.toNat : Int) * (decodeFastFact fs nVars stride fid.toNat).div =
           (q.toNat : Int) * (dNew.toNat : Int))) ∨
       (decodeFastFact fs nVars stride fid.toNat).kind = 1)) ?_ ?_
    · rintro ⟨⟩ m2 ⟨rfl, hOkKind⟩
      refine acc128_mul_add_loop hMulAdd (fbaseBv := fid * ms.getD 5 0#64) (nslotsBv := nslotsBv)
        (w := w) (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
        hnvLe hstrEq (hasJLen.trans hasLen) hfbaseEq hfbaseBnd hnslots (sep4_34 hmJ)
        (fun as' m' hal hm' => hFail0 fs as' m' rfl (hal.trans hasJLen) (sep4_34_back hm')) ?_
      intro asS mS hasSLen hmS hSdone
      have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
        bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hjLt hkMax) (by decide))
      have ho3 : (offJ + 3#64).toNat = offJ.toNat + 3 :=
        bv64_add_k_toNat offJ 3 (Nat.lt_of_le_of_lt hoffBnd (Nat.lt_trans hcsLt (by decide)))
      refine Common.wp_step_add_i64 (hJRec (offJ + 3#64, j + 1#64, ()) mS
        (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
        ⟨asS, hasSLen.trans hasJLen, sep4_34_back hmS, hj1 ▸ hjLt,
          by rw [ho3, hj1, hoffJ, mul3_succ_add], ?_⟩)
      intro ctx hAll
      rw [acc128Eval_step_of_sdone ctx asJ asS fs nVars stride fid.toNat w hSdone]
      exact dvdcomb_accum_step_holds ctx (decodeFastFact fs nVars stride fid.toNat) w dNew q
        (acc128Eval ctx asJ nVars) (hAll fid.toNat hidLt) hwNe hOkKind (hInvJ ctx hAll)
    · intro Jchk hJchk
      refine Common.wp_jnz_eq (fun hfk2 => ?_) (fun _ =>
        Common.wp_jnz_ne (fun _ => hFailJ) fun hfk1 =>
          hJchk () mJ ⟨rfl, Or.inr (congrArg BitVec.toNat hfk1)⟩)
      have hfb1 : fid.toNat * stride + 1 < fs.length := lt_add3_1 hfb3
      refine wp_load_add_getD hfbaseEq (Nat.lt_trans hfb1 hfsMax) hfb1 hmFacts <|
        Common.wp_step_lshr_i64 <|
        Common.gc_wp_join_tup _ _ (fun ⟨wm, ()⟩ m3 => mJ = m3 ∧
          wm = if (w >>> 63#64) ≠ 0#64 then 0#64 - w else w) ?_ ?_
      · rintro ⟨wm, ⟨⟩⟩ m3 ⟨rfl, hwm⟩
        refine wp_step_umulw64 (wp_step_umulw64 (Common.wp_jnz_ne (fun _ => hFailJ) fun hlo =>
          Common.wp_jnz_ne (fun _ => hFailJ) fun hhi =>
          hJchk () mJ ⟨rfl, Or.inl ⟨congrArg BitVec.toNat hfk2,
            hwm ▸ bv64_mul_eq_of_umulw hlo hhi⟩⟩))
      · intro Jwm hJwm
        refine Common.wp_jnz_ne
          (fun hne => Common.wp_step_sub_i64 (hJwm (0#64 - w, ()) mJ
            ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩))
          (fun heq => hJwm (w, ()) mJ ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩)
  · have hjEq : j.toNat = k.toNat := Nat.le_antisymm hjLe hjGe
    let slotPred : Nat → BitVec 64 → Prop := fun u v =>
      (rflag ≠ 0#64 → v.toInt = (acc128Val asJ u).emod (Int.ofNat dNew.toNat)) ∧
      (rflag = 0#64 → v.toInt = acc128Val asJ u)
    refine fast_acc_finish_skeleton (kindArg := .imm 2) (divArg := .var dNew)
      (kindVal := 2#64) (divVal := dNew) (slotPred := slotPred)
      (slotBody := fun dst s Jf =>
        Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun pOk =>
            Expr.let_ (opCmp .eq (.var pOk.fst) (.imm 0)) fun p15 =>
            Expr.jnz (.var p15.fst) eDivRet0
              (Expr.let_ (opAdd (.var s) (.imm 1)) fun p16 => Expr.jump Jf (.var p16.fst, ())))
            Blocks.nil)
          fun Jok =>
            Expr.let_ (opCmp .ne (.var rflag) (.imm 0)) fun pRf =>
            Expr.jnz (.var pRf.fst)
              (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
                  (.var aPtr, .var dNew, .var fPtr, ()) fun p14 =>
                Expr.jump Jok.fst (.var p14.fst, ()))
              (eFastFinishSlotAddr acc facts dst s fun aPtr fPtr =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
                  (.var aPtr, .var fPtr, ()) fun p14 =>
                Expr.jump Jok.fst (.var p14.fst, ())))
      (Or.inr rfl) (Or.inl rfl)
      hmsLen hnvLe hmfLe hstrEq hnfLt hfsLen rfl rfl rfl hnslots hmJ ?_ ?_
    · intro s fsF mF Jf hsLt hfsFLen hdstEq hmF hNext
      have hdstBnd : nFacts * stride + stride ≤ fsF.length :=
        hfsFLen ▸ hfsLen ▸ mul_step_le hnfLt
      let Jpost : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨ret, ()⟩ m' =>
        ∃ v' : BitVec 64, (ret = 0#64 ∨ ret = 1#64) ∧
          (array64 cert cs ⋆ array64 mPtr ms ⋆
            array64 facts (fsF.set (nFacts * stride + 2 + s.toNat) v') ⋆
            array64 acc asJ ⋆ R) m' ∧ (ret = 1#64 → slotPred s.toNat v')
      refine Common.gc_wp_join_tup _ _ Jpost ?_ ?_
      · rintro ⟨ret, ⟨⟩⟩ m' ⟨v', hret, hm', hok⟩
        refine wp_eq_imm_jnz
          (fun _ => hFail0 _ asJ m' (List.length_set.trans hfsFLen) hasJLen hm')
          (fun hne => hNext v' m' hm' (hok (bv64_eq1 hret hne)))
      · intro Jok hJok
        refine wp_ne_imm_jnz (fun hrf => ?_) (fun hrf => ?_)
        · refine acc128_finish_mod_slot_step hFinMod (fsS := fsF)
            (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
            hnvLe hstrEq (hasJLen.trans hasLen) hdstEq hdstBnd hsLt (sep4_34 hmF) ?_
          intro ret v' m' hret hm' hok
          exact hJok (ret, ()) m' ⟨v', hret, sep4_34_back hm', fun h1 =>
            ⟨fun _ => (hok h1).2.2, fun h0 => absurd h0 hrf⟩⟩
        · refine acc128_finish_slot_jump hFin (fsS := fsF)
            (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
            hnvLe hstrEq (hasJLen.trans hasLen) hdstEq hdstBnd hsLt (sep4_34 hmF) ?_
          intro ret v' m' hret hm' hok
          exact hJok (ret, ()) m' ⟨v', hret, sep4_34_back hm', fun h1 =>
            ⟨fun hne => absurd hrf hne, fun _ => hok h1⟩⟩
    · intro ms' fsF m' hms'Len hfsFLen hm' hms'Eq hFPres hFk hFd hFvals
      refine hQ 1#64 ms' fsF asJ m' (Or.inr rfl) hms'Len hfsFLen hasJLen hm' (fun _ => ?_)
      have hoffGe : off0 ≤ offJ.toNat :=
        hoffJ ▸ Nat.le_trans (Nat.le_add_right off0 3) (Nat.le_add_right (off0 + 3) (3 * j.toNat))
      have ⟨hCfg, hSp, hNf1, hOffGe, hOffLe⟩ := fast_meta_set16_post ms ms' offJ nFacts
        maxFacts cs.length hmsLen rfl hnfLt hmfLe hoffGe (hoffJ ▸ hjEq ▸ hoffEnd)
        (by rw [hms'Eq, getD0_eq_getElem ms 1 (hmsLen ▸ by decide)])
      refine ⟨⟨hms'Len, hCfg⟩, hSp, hNf1, hnfLt, hOffGe, hOffLe, hFPres, fun ctx hAll =>
        (GrindScalarCoeff.i64 nVars maxFacts 0 stride).dvdcomb_rule_holds ctx asJ fsF nFacts
          (Int.ofNat dNew.toNat) (decide (rflag ≠ 0#64)) (Int.ofNat_lt.mpr hdNewPos)
          (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [hFk]; rfl)
          (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [hFd])
          (rflag_ite_eq (Nat.add_zero (nFacts * stride + 2) ▸ hFvals 0 (Nat.zero_lt_succ _) :
            slotPred 0 (fsF.getD (nFacts * stride + 2) 0#64)))
          (fun v hv => by
            change (decodeFastFact fsF nVars stride nFacts).coeffs.getD v 0 = _
            rw [decodeFastFact_coeff_eq fsF nVars stride nFacts v hv]
            exact rflag_ite_eq (add2_succ (nFacts * stride) v ▸
              hFvals (v + 1) (Nat.succ_lt_succ hv) :
                slotPred (v + 1) (fsF.getD (nFacts * stride + 3 + v) 0#64)))
          (hInvJ ctx hAll)⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
