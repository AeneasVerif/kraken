/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64Proofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64TopProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `frat_eval_i64` (`GrindCheckers.Field.Proofs.I64DriverProofs`)

Proves the shared Mode-0 `FRAT1` header/stream bridge `validFratRpnEq_of_evals` (reused by both
`frat_eval_i64_wp` and `frat_eval_bn_wp`) and verifies `frat_eval_i64_wp` with
`framecalc.check true` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-- Shared Mode-0 `FRAT1` soundness assembly from word-slice LHS/RHS `runRpnRat` runs. -/
public theorem validFratRpnEq_of_evals {probBs : List UInt8} {pWords : List (BitVec 64)}
    (hdiv : probBs.length % 8 = 0) (h32 : 32 ≤ probBs.length)
    (hpLen : pWords.length = probBs.length / 8)
    (hval : limbsVal pWords = littleEndian probBs)
    (hmag : (littleEndian probBs) &&& mask64 = fratMagicRpn)
    (hlOpsNz : ((littleEndian probBs >>> 64) &&& mask64) ≠ 0)
    (hrOpsNz : ((littleEndian probBs >>> 192) &&& mask64) ≠ 0)
    (hlWPos : 0 < ((littleEndian probBs >>> 128) &&& mask64))
    (hltW : 4 + ((littleEndian probBs >>> 128) &&& mask64) < pWords.length)
    {qL qR : Rat}
    (hrunL : runRpnRat pWords[1]!.toNat pWords[2]!.toNat
      (limbsVal (pWords.extract 4 (4 + pWords[2]!.toNat))) [] = some qL)
    (hrunR : runRpnRat pWords[3]!.toNat (pWords.length - 4 - pWords[2]!.toNat)
      (limbsVal (pWords.drop (4 + pWords[2]!.toNat))) [] = some qR)
    (hqEq : qL = qR) :
    validFratRpnEq probBs := by
  have hw1 : pWords[1]!.toNat = (littleEndian probBs >>> 64) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hval]
  have hw2 : pWords[2]!.toNat = (littleEndian probBs >>> 128) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hval]
  have hw3 : pWords[3]!.toNat = (littleEndian probBs >>> 192) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hval]
  let lw := pWords[2]!.toNat
  have hLval : limbsVal (pWords.extract 4 (4 + lw)) =
      (littleEndian probBs >>> 256) % 2 ^ (64 * lw) := by
    rw [limbsVal_extract pWords 4 lw, hval]
  have hrunL' : runRpnRat ((littleEndian probBs >>> 64) &&& mask64)
      ((littleEndian probBs >>> 128) &&& mask64)
      (littleEndian probBs >>> 256) [] = some qL := by
    rw [← hw1, ← hw2, ← runRpnRat_mod]
    simpa only [lw, hLval] using hrunL
  let rw := pWords.length - 4 - lw
  have hdrop_eq : pWords.drop (4 + lw) = pWords.extract (4 + lw) ((4 + lw) + rw) := by
    have hsum : (4 + lw) + rw = pWords.length := by omega
    rw [hsum, List.extract_eq_take_drop, List.take_of_length_le (by simp)]
  have hRval : limbsVal (pWords.drop (4 + lw)) =
      (littleEndian probBs >>> (256 + 64 * lw)) % 2 ^ (64 * rw) := by
    rw [hdrop_eq, limbsVal_extract pWords (4 + lw) rw, hval,
      show 64 * (4 + lw) = 256 + 64 * lw by omega]
  have hrunR' : runRpnRat ((littleEndian probBs >>> 192) &&& mask64)
      (probBs.length / 8 - 4 - ((littleEndian probBs >>> 128) &&& mask64))
      (littleEndian probBs >>> (256 + 64 * ((littleEndian probBs >>> 128) &&& mask64))) [] =
      some qR := by
    rw [← hw3, ← hw2, ← hpLen, ← runRpnRat_mod]
    simpa only [lw, rw, hRval] using hrunR
  refine ⟨hdiv, h32, hmag, by omega, by omega, hlWPos, ?_, qL, qR, hrunL', hrunR', hqEq⟩
  simpa only [hpLen] using hltW

/-- Split `pWords` into `4`-word header, `lhsWXs`, and `rhsWXs`. -/
public theorem prob_words_split3 (probPtr : BitVec 64) (pWords : List (BitVec 64))
    (lw : Nat) (hlt : 4 + lw < pWords.length) (hfit : 8 * pWords.length < 2 ^ 64) :
    let hdr := pWords.take 4
    let lhsWXs := pWords.extract 4 (4 + lw)
    let rhsWXs := pWords.drop (4 + lw)
    hdr.length = 4 ∧ lhsWXs.length = lw ∧ rhsWXs.length = pWords.length - 4 - lw ∧
    hdr[1]! = pWords[1]! ∧ hdr[2]! = pWords[2]! ∧ hdr[3]! = pWords[3]! ∧
    probPtr + 8#64 * (4#64 + BitVec.ofNat 64 lw) =
      probPtr + BitVec.ofNat 64 (8 * (4 + lw)) ∧
    array64 probPtr pWords =
      (array64 probPtr hdr ⋆
        array64 (probPtr + 32#64) lhsWXs ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs) := by
  dsimp only
  have hlen1 : (pWords.take 4).length = 4 := List.length_take_of_le (by omega)
  have hlen2 : (pWords.extract 4 (4 + lw)).length = lw := by
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take, List.length_drop]
    omega
  have hlen3 : (pWords.drop (4 + lw)).length = pWords.length - 4 - lw := by
    rw [List.length_drop]; omega
  have hg1 : (pWords.take 4)[1]! = pWords[1]! := by
    rw [getElem!_pos _ 1 (by omega), getElem!_pos _ 1 (by omega), List.getElem_take]
  have hg2 : (pWords.take 4)[2]! = pWords[2]! := by
    rw [getElem!_pos _ 2 (by omega), getElem!_pos _ 2 (by omega), List.getElem_take]
  have hg3 : (pWords.take 4)[3]! = pWords[3]! := by
    rw [getElem!_pos _ 3 (by omega), getElem!_pos _ 3 (by omega), List.getElem_take]
  have hptr : probPtr + 8#64 * (4#64 + BitVec.ofNat 64 lw) =
      probPtr + BitVec.ofNat 64 (8 * (4 + lw)) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : lw < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 + lw < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (4 + lw) < 2 ^ 64)]
  refine ⟨hlen1, hlen2, hlen3, hg1, hg2, hg3, hptr, ?_⟩
  simpa only [show BitVec.ofNat 64 (8 * 4) = 32#64 by decide] using
    array64_extract_range probPtr pWords 4 lw (by omega)

private theorem i64Slot_cross_eq {ls ln ld rs rn rd : BitVec 64} {qL qR : Rat}
    (hL : I64SlotInv ls ln ld qL) (hR : I64SlotInv rs rn rd qR)
    (hlnNz : ln ≠ 0#64) (hrnNz : rn ≠ 0#64) (hsEq : ls = rs)
    (hlo : ln * rd = rn * ld)
    (hhi : BitVec.ofNat 64 (ln.toNat * rd.toNat / 2 ^ 64) =
      BitVec.ofNat 64 (rn.toNat * ld.toNat / 2 ^ 64)) :
    qL = qR := by
  rcases hL with ⟨hldNz, _, hqL⟩
  rcases hR with ⟨hrdNz, _, hqR⟩
  have hcross := umulw64_eq_iff hlo hhi
  rw [hqL, hqR, hsEq]
  exact (ratOfSigned_eq_iff_cross
    (bv64_toNat_pos_of_ne hldNz) (bv64_toNat_pos_of_ne hrdNz)).mpr
    (Or.inr ⟨bv64_toNat_pos_of_ne hlnNz, bv64_toNat_pos_of_ne hrnNz, rfl, hcross⟩)

private theorem i64Slot_both_zero_eq {ls ln ld rs rn rd : BitVec 64} {qL qR : Rat}
    (hL : I64SlotInv ls ln ld qL) (hR : I64SlotInv rs rn rd qR)
    (hln0 : ln = 0#64) (hrn0 : rn = 0#64) :
    qL = qR := by
  rcases hL with ⟨_, _, hqL⟩
  rcases hR with ⟨_, _, hqR⟩
  rw [hqL, hqR, hln0, hrn0, BitVec.toNat_zero, ratOfSigned_zero_num, ratOfSigned_zero_num]

public theorem frat_i64_eval_expr_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_i64_eval_expr" fratI64EvalExprSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {wordsPtr nWords nOps stkPtr maxStk : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (wXs stkXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hnW : nWords.val.toNat = wXs.length)
    (hcap : 3 * maxStk.val.toNat ≤ stkXs.length)
    (hfit : 8 * wXs.length ≤ 2 ^ 64)
    (hm : (array64 wordsPtr.val wXs ⋆ array64 stkPtr.val stkXs ⋆ R) m)
    (hk : ∀ rc stkXs' m',
      stkXs'.length = stkXs.length →
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → ∃ q : Rat,
        runRpnRat nOps.val.toNat nWords.val.toNat (limbsVal wXs) [] = some q ∧
        1 ≤ stkXs'.length / 3 ∧ I64SlotInv stkXs'[0]! stkXs'[1]! stkXs'[2]! q) →
      (array64 wordsPtr.val wXs ⋆ array64 stkPtr.val stkXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "frat_i64_eval_expr"
        (wordsPtr, nWords, nOps, stkPtr, maxStk, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨wXs, stkXs, R, hnW, hcap, hfit, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- Pure register comparison tail of `frat_eval_i64` (zero memory accesses). -/
private theorem frat_eval_i64_cmp_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ls0 ln0 ld0 rs rn rd : Val i64} {qL qR : Rat} {m : Mem 64}
    (hL : I64SlotInv ls0 ln0 ld0 qL) (hR : I64SlotInv rs rn rd qR)
    (hDone : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → qL = qR) → Q (rc, ()) m) :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ln0) (Arg.imm 0#64)) fun p1 =>
          Expr.jnz (Arg.var p1.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var rn) (Arg.imm 0#64)) fun p2 =>
            Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0#64, ()))
              (Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ls0) (Arg.var rs)) fun p3 =>
              Expr.jnz (Arg.var p3.fst) (Expr.ret (Arg.imm 0#64, ()))
                (Expr.let_ (op2 (.umulw 64) (Arg.var ln0) (Arg.var rd)) fun pm1 =>
                Expr.let_ (op2 (.umulw 64) (Arg.var rn) (Arg.var ld0)) fun pm2 =>
                Expr.group
                  (fun _ => Blocks.cons (fun (res : Tup Val [i64]) =>
                    Expr.ret (Arg.var res.fst, ())) Blocks.nil)
                  fun Jret =>
                  Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pm1.fst) (Arg.var pm2.fst))
                    fun pe1 =>
                  Expr.jnz (Arg.var pe1.fst)
                    (Expr.let_ (op2 (.cmp .eq i64 Ty.bool)
                      (Arg.var pm1.snd.fst) (Arg.var pm2.snd.fst)) fun pe2 =>
                      Expr.jnz (Arg.var pe2.fst)
                        (Expr.jump Jret.fst (Arg.imm 1#64, ()))
                        (Expr.jump Jret.fst (Arg.imm 0#64, ())))
                    (Expr.jump Jret.fst (Arg.imm 0#64, ())))))) Blocks.nil)
        fun Jz =>
        Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var ln0) (Arg.imm 0#64)) fun pz1 =>
        Expr.jnz (Arg.var pz1.fst)
          (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var rn) (Arg.imm 0#64)) fun pz2 =>
            Expr.jnz (Arg.var pz2.fst) (Expr.ret (Arg.imm 1#64, ())) (Expr.jump Jz.fst ()))
          (Expr.jump Jz.fst ())) m := by
  intro ⟨Jz, ⟨⟩⟩ ⟨hJz, _⟩
  dsimp only
  have hElse : Jz () m := by
    apply hJz () m
    have hRej0 : Q (0#64, ()) m := hDone 0#64 (Or.inl rfl) (by simp)
    t_wp_unfold_all
    refine ⟨fun _ => hRej0, fun hlnNz => ⟨fun _ => hRej0, fun hrnNz =>
      ⟨fun _ => hRej0, fun hsEq => ?_⟩⟩⟩
    intro ⟨Jret, ⟨⟩⟩ ⟨hJret, _⟩
    dsimp only
    have hRet0 : Jret (0#64, ()) m := hJret (0#64, ()) m (by rw [wp_ret]; exact hRej0)
    t_wp_unfold_all
    refine ⟨fun hloEq => ⟨fun hhiEq => ?_, fun _ => hRet0⟩, fun _ => hRet0⟩
    apply hJret (1#64, ()) m
    rw [wp_ret]
    exact hDone 1#64 (Or.inr (Or.inl rfl)) fun _ =>
      i64Slot_cross_eq hL hR hlnNz hrnNz hsEq hloEq hhiEq
  t_wp_unfold_all
  exact ⟨fun hln0 => ⟨fun hrn0 =>
    hDone 1#64 (Or.inr (Or.inl rfl)) fun _ => i64Slot_both_zero_eq hL hR hln0 hrn0,
    fun _ => hElse⟩, fun _ => hElse⟩

public theorem frat_eval_i64_wp (Γ : Env)
    (hEval : Γ.Has "frat_i64_eval_expr" fratI64EvalExprSpec) :
    ∀ xs m Q X, fratEvalI64Spec xs m Q X →
      Func.wp Γ frat_eval_i64.body xs m Q X := by
  rintro ⟨probPtr, totalWords, workPtr, workWords, ⟨⟩⟩ m Q X
    ⟨probBs, wXs, R, hdiv, h32, hprobLt, htotW, hworkW, hmag, hlOpsNz, hrOpsNz, hlWPos, hltW,
      hm, hQ⟩
  have hprobMul : probBs.length = 8 * totalWords.toNat := by omega
  obtain ⟨pWords, hpLen, hpVal, hbytesEq⟩ :=
    bytes_to_array64_field (a := probPtr) hprobMul (by omega)
  have hlwEq : pWords[2]!.toNat = (littleEndian probBs >>> 128) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hpVal]
  let lw := pWords[2]!.toNat
  have hltW' : 4 + lw < pWords.length := by rw [hpLen]; simpa only [lw, hlwEq] using hltW
  have hsp := prob_words_split3 probPtr pWords lw hltW' (by omega)
  dsimp only at hsp
  rcases hsp with ⟨hhdrL, hlhsL, hrhsL, hg1, hg2, hg3, hptrR, hpSplit⟩
  let hdr := pWords.take 4
  let lhsWXs := pWords.extract 4 (4 + lw)
  let rhsWXs := pWords.drop (4 + lw)
  have hRejoinProb :
      (array64 probPtr hdr ⋆
        array64 (probPtr + 32#64) lhsWXs ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs) =
      bytes probPtr probBs := by
    rw [hbytesEq, hpSplit]
  dsimp only [Func.wp, frat_eval_i64, frat_eval_i64_body]
  refine wp_step_cmp_i64 .ult ?_
  rw [wp_jnz]
  constructor
  · intro _; rw [wp_ret]; exact hQ 2#64 wXs m rfl (Or.inr (Or.inr rfl)) (by simp) hm
  · intro hwwB
    have hwwGe : 387 ≤ workWords.toNat := by
      dsimp only [Arg.val, CmpOp.evalBits] at hwwB
      have h := of_decide_eq_false hwwB
      change ¬ (workWords.toNat < 387) at h; omega
    have hwSplit : array64 workPtr wXs =
        (array64 workPtr (wXs.take 3) ⋆ array64 (workPtr + 24#64) (wXs.drop 3)) := by
      simpa only [show BitVec.ofNat 64 (8 * 3) = 24#64 by decide] using
        array64_split2 workPtr wXs 3 (by omega)
    let save0 := wXs.take 3
    let stk0 := wXs.drop 3
    have hsave0L : save0.length = 3 := List.length_take_of_le (by omega)
    have hstk0L : stk0.length = wXs.length - 3 := List.length_drop
    have hmHdr : (array64 probPtr hdr ⋆
        (array64 (probPtr + 32#64) lhsWXs ⋆
          array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 workPtr save0 ⋆ array64 (workPtr + 24#64) stk0 ⋆ R)) m := by
      rw [hbytesEq, hpSplit, hwSplit] at hm
      framecalc using hm
    clear hm
    have hRejoin : ∀ (sv st : List (BitVec 64)) (m' : Mem 64),
        sv.length = 3 → st.length = stk0.length →
        (array64 probPtr hdr ⋆
          array64 (probPtr + 32#64) lhsWXs ⋆
          array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 workPtr sv ⋆ array64 (workPtr + 24#64) st ⋆ R) m' →
        ∃ wXs', wXs'.length = wXs.length ∧
          (bytes probPtr probBs ⋆ array64 workPtr wXs' ⋆ R) m' := by
      intro sv st m' hsvL hstL hm'
      refine ⟨sv ++ st, by simp [hsvL, hstL, hstk0L]; omega, ?_⟩
      have hwJ : array64 workPtr (sv ++ st) =
          (array64 workPtr sv ⋆ array64 (workPtr + 24#64) st) := by
        rw [array64_append, hsvL, show BitVec.ofNat 64 (8 * 3) = 24#64 by decide]
      rw [← hRejoinProb, hwJ]
      framecalc using hm'
    have hstkCapDiv : 3 * ((workWords - 3#64) / 3#64).toNat ≤ stk0.length := by
      have hsub : (workWords - 3#64).toNat = workWords.toNat - 3 := by
        rw [BitVec.toNat_sub_of_le (by bv_omega)]; rfl
      rw [BitVec.toNat_udiv, hsub, show (3#64 : BitVec 64).toNat = 3 from rfl]
      have hle := Nat.mul_div_le (workWords.toNat - 3) 3
      omega
    have hstkCap256 : BitVec.ult 256#64 ((workWords - 3#64) / 3#64) = true →
        3 * (256#64 : BitVec 64).toNat ≤ stk0.length := by
      intro hgt256
      have hdivGt : 256 < ((workWords - 3#64) / 3#64).toNat := by
        simpa [BitVec.ult] using hgt256
      change 3 * 256 ≤ stk0.length; omega
    refine wp_step_sub_i64 ?_
    refine wp_step_udiv64 (by decide) ?_
    intro ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩
    dsimp only [Arg.val]
    have hBody : ∀ (ms : BitVec 64), 3 * ms.toNat ≤ stk0.length → Js (ms, ()) m := by
      intro ms hmsCap
      apply hJs (ms, ()) m
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by rw [hhdrL]; decide) hmHdr ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by rw [hhdrL]; decide) hmHdr ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by rw [hhdrL]; decide) hmHdr ?_
      refine wp_step_add_i64 ?_; refine wp_step_sub_i64 ?_; refine wp_step_sub_i64 ?_
      refine wp_step_add_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_step_add_i64 ?_
      have hhlops : hdr[1]'(by rw [hhdrL]; decide) = pWords[1]! := by
        rw [← getElem!_pos hdr 1 (by rw [hhdrL]; decide)]; exact hg1
      have hhlhs : hdr[2]'(by rw [hhdrL]; decide) = pWords[2]! := by
        rw [← getElem!_pos hdr 2 (by rw [hhdrL]; decide)]; exact hg2
      have hhrhs : hdr[3]'(by rw [hhdrL]; decide) = pWords[3]! := by
        rw [← getElem!_pos hdr 3 (by rw [hhdrL]; decide)]; exact hg3
      have hlhsW_toNat : (hdr[2]'(by rw [hhdrL]; decide)).toNat = lhsWXs.length := by
        rw [hhlhs, hlhsL]
      have hrhsW_toNat : (totalWords - 4#64 - hdr[2]'(by rw [hhdrL]; decide)).toNat =
          rhsWXs.length := by
        rw [hhlhs, hrhsL, hpLen]
        have h1 : (totalWords - 4#64).toNat = totalWords.toNat - 4 := by
          rw [BitVec.toNat_sub_of_le (by bv_omega)]; rfl
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, h1]; dsimp only [lw] at hltW'; omega), h1]
      have hptrR' : probPtr + (8 : BitVec 64) * ((4 : BitVec 64) +
          hdr[2]'(by rw [hhdrL]; decide)) =
          probPtr + BitVec.ofNat 64 (8 * (4 + lw)) := by
        change probPtr + 8#64 * (4#64 + hdr[2]'(by rw [hhdrL]; decide)) = _
        rw [hhlhs, ← show BitVec.ofNat 64 lw = pWords[2]! by
          dsimp only [lw]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
        exact hptrR
      apply frat_i64_eval_expr_call_wp hEval lhsWXs stk0
        (R := array64 probPtr hdr ⋆
          array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆
          array64 workPtr save0 ⋆ R)
        (by dsimp only [Arg.val]; exact hlhsW_toNat)
        (by dsimp only [Arg.val]; exact hmsCap)
        (by dsimp only [lhsWXs]; rw [hlhsL]; omega)
        (by dsimp only [Arg.val]; framecalc using hmHdr)
      intro rc1 stk1 m1 hstk1L hrc1 hrc1Ok hm1
      dsimp only [Arg.val] at hm1 ⊢
      refine wp_step_cmp_i64 .ne ?_
      rw [wp_jnz]
      constructor
      · intro hne1B
        rw [wp_ret]
        dsimp only [Arg.val, CmpOp.evalBits] at hne1B
        have hne1 : rc1 ≠ 1#64 := of_decide_eq_true hne1B
        obtain ⟨wXs', hwL', hmF⟩ := hRejoin save0 stk1 m1 hsave0L hstk1L (by framecalc using hm1)
        exact hQ rc1 wXs' m1 hwL' hrc1 (fun h1 => absurd h1 hne1) hmF
      · intro heq1B
        dsimp only [Arg.val, CmpOp.evalBits] at heq1B
        have hrc1_eq : rc1 = 1#64 := Classical.not_not.mp (of_decide_eq_false heq1B)
        obtain ⟨qL, hrunL, _, hslotL⟩ := hrc1Ok hrc1_eq
        have hstk1_ge3 : 3 ≤ stk1.length := by omega
        have hm1Stk : (array64 (workPtr + 24#64) stk1 ⋆
            (array64 workPtr save0 ⋆ array64 probPtr hdr ⋆ array64 (probPtr + 32#64) lhsWXs ⋆
              array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) m1 := by
          framecalc using hm1
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm1Stk ?_
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hm1Stk ?_
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hm1Stk ?_
        have hm1Save : (array64 workPtr save0 ⋆
            (array64 (workPtr + 24#64) stk1 ⋆ array64 probPtr hdr ⋆
              array64 (probPtr + 32#64) lhsWXs ⋆
              array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) m1 := by
          framecalc using hm1
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm1Save ?_
        intro m2 hm2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 1) (by dsimp [Arg.val]) (by simp [hsave0L]) hm2 ?_
        intro m3 hm3
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 2) (by dsimp [Arg.val]) (by simp [hsave0L]) hm3 ?_
        intro m4 hm4
        let save1 := ((save0.set 0 stk1[0]).set 1 stk1[1]).set 2 stk1[2]
        have hsave1L : save1.length = 3 := by simp [save1, hsave0L]
        apply frat_i64_eval_expr_call_wp hEval rhsWXs stk1
          (R := array64 workPtr save1 ⋆ array64 probPtr hdr ⋆
            array64 (probPtr + 32#64) lhsWXs ⋆ R)
          (by dsimp only [Arg.val]; exact hrhsW_toNat)
          (by dsimp only [Arg.val]; rw [hstk1L]; exact hmsCap)
          (by dsimp only [rhsWXs]; rw [hrhsL]; omega)
          (by
            dsimp only [Arg.val, save1] at hm4 ⊢
            rw [hptrR', show (24 : BitVec 64) = 24#64 from rfl]
            framecalc using hm4)
        intro rc2 stk2 m5 hstk2L hrc2 hrc2Ok hm5
        dsimp only [Arg.val] at hm5 ⊢
        refine wp_step_cmp_i64 .ne ?_
        rw [wp_jnz]
        constructor
        · intro hne2B
          rw [wp_ret]
          dsimp only [Arg.val, CmpOp.evalBits] at hne2B
          have hne2 : rc2 ≠ 1#64 := of_decide_eq_true hne2B
          obtain ⟨wXs', hwL', hmF⟩ := hRejoin save1 stk2 m5 hsave1L (by omega)
            (by rw [hptrR'] at hm5; framecalc using hm5)
          exact hQ rc2 wXs' m5 hwL' hrc2 (fun h1 => absurd h1 hne2) hmF
        · intro heq2B
          dsimp only [Arg.val, CmpOp.evalBits] at heq2B
          have hrc2_eq : rc2 = 1#64 := Classical.not_not.mp (of_decide_eq_false heq2B)
          obtain ⟨qR, hrunR, _, hslotR⟩ := hrc2Ok hrc2_eq
          have hstk2_ge3 : 3 ≤ stk2.length := by omega
          have hm5Stk : (array64 (workPtr + 24#64) stk2 ⋆
              (array64 workPtr save1 ⋆ array64 probPtr hdr ⋆
                array64 (probPtr + 32#64) lhsWXs ⋆
                array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) m5 := by
            rw [hptrR'] at hm5; framecalc using hm5
          have hm5Save : (array64 workPtr save1 ⋆
              (array64 (workPtr + 24#64) stk2 ⋆ array64 probPtr hdr ⋆
                array64 (probPtr + 32#64) lhsWXs ⋆
                array64 (probPtr + BitVec.ofNat 64 (8 * (4 + lw))) rhsWXs ⋆ R)) m5 := by
            framecalc using hm5Stk
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm5Stk ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hm5Stk ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hm5Stk ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm5Save ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hm5Save ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hm5Save ?_
          have hsv0 : save1[0]'(by omega) = stk1[0]! := by
            dsimp only [save1]
            rw [List.getElem_set, ite_eq_right (by decide), List.getElem_set,
              ite_eq_right (by decide), List.getElem_set, ite_eq_left rfl,
              getElem!_pos stk1 0 (by omega)]
          have hsv1 : save1[1]'(by omega) = stk1[1]! := by
            dsimp only [save1]
            rw [List.getElem_set, ite_eq_right (by decide), List.getElem_set,
              ite_eq_left rfl, getElem!_pos stk1 1 (by omega)]
          have hsv2 : save1[2]'(by omega) = stk1[2]! := by
            dsimp only [save1]
            rw [List.getElem_set, ite_eq_left rfl, getElem!_pos stk1 2 (by omega)]
          have hslotL' : I64SlotInv (save1[0]'(by omega)) (save1[1]'(by omega))
              (save1[2]'(by omega)) qL := by
            rwa [hsv0, hsv1, hsv2]
          have hslotR' : I64SlotInv (stk2[0]'(by omega)) (stk2[1]'(by omega))
              (stk2[2]'(by omega)) qR := by
            rwa [getElem!_pos stk2 0 (by omega), getElem!_pos stk2 1 (by omega),
              getElem!_pos stk2 2 (by omega)] at hslotR
          refine frat_eval_i64_cmp_tail_wp hslotL' hslotR' fun rc hrc hqEq => ?_
          obtain ⟨wXs', hwL', hmF⟩ := hRejoin save1 stk2 m5 hsave1L (by omega)
            (by framecalc using hm5Save)
          refine hQ rc wXs' m5 hwL' hrc (fun h1 => ?_) hmF
          dsimp only [Arg.val] at hrunL hrunR
          rw [show (4 : BitVec 64) = 4#64 from rfl] at hrunR
          rw [hhlops, hhlhs] at hrunL
          rw [hhrhs, hrhsW_toNat, hrhsL] at hrunR
          dsimp only [lhsWXs, lw] at hrunL
          dsimp only [rhsWXs, lw] at hrunR
          exact validFratRpnEq_of_evals hdiv h32 (by rw [hpLen, htotW]) hpVal hmag hlOpsNz hrOpsNz
            hlWPos (by rw [← hlwEq]; exact hltW') hrunL hrunR (hqEq h1)
    refine wp_step_cmp_i64 .ugt ?_
    rw [wp_jnz]
    constructor
    · intro hgt; rw [wp_jump]; exact hBody 256#64 (hstkCap256 hgt)
    · intro _; rw [wp_jump]; exact hBody ((workWords - 3#64) / 3#64) hstkCapDiv

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
