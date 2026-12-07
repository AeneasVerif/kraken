/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step

/-!
# Mode 1 Top-Level WP Proofs: `lia_check_bn` & `lia_check_bytes` (`ProofsBnCheck`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for:
- `lia_check_bn(prob, pwords, cert, cwords, work, wwords)` (`liaCheckWordsSpec`)
- `lia_check_bytes(prob, plen, cert, clen, work, wlen)` (`liaCheckBytesSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. 6-Segment Workspace Split/Rejoin & Step-Dispatch Helpers -/

private theorem array64_split6 (w : BitVec 64) (ws : List (BitVec 64))
    (n0 n1 n2 n3 n4 : Nat) (hsum : n0 + n1 + n2 + n3 + n4 ≤ ws.length) :
    array64 w ws =
      (array64 w (ws.take n0) ⋆
        array64 (w + BitVec.ofNat 64 (8 * n0)) ((ws.drop n0).take n1) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) ((ws.drop (n0 + n1)).take n2) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) ((ws.drop (n0 + n1 + n2)).take n3) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3)))
          ((ws.drop (n0 + n1 + n2 + n3)).take n4) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3 + n4)))
          (ws.drop (n0 + n1 + n2 + n3 + n4))) := by
  have haddr : ∀ a b : Nat,
      w + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        w + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  rw [array64_split_at w ws n0 (by omega)]
  rw [array64_split_at (w + BitVec.ofNat 64 (8 * n0)) (ws.drop n0) n1 (by simp; omega)]
  rw [haddr n0 n1, List.drop_drop]
  rw [array64_split_at (w + BitVec.ofNat 64 (8 * (n0 + n1))) (ws.drop (n0 + n1)) n2
    (by simp; omega)]
  rw [haddr (n0 + n1) n2, List.drop_drop]
  rw [array64_split_at (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) (ws.drop (n0 + n1 + n2)) n3
    (by simp; omega)]
  rw [haddr (n0 + n1 + n2) n3, List.drop_drop]
  rw [array64_split_at (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3)))
    (ws.drop (n0 + n1 + n2 + n3)) n4 (by simp; omega)]
  rw [haddr (n0 + n1 + n2 + n3) n4, List.drop_drop]
  simp only [sep_assoc]

private theorem array64_join6 (w : BitVec 64) {n0 n1 n2 n3 n4 : Nat}
    (l0 l1 l2 l3 l4 l5 : List (BitVec 64))
    (h0 : l0.length = n0) (h1 : l1.length = n1) (h2 : l2.length = n2)
    (h3 : l3.length = n3) (h4 : l4.length = n4) :
    (array64 w l0 ⋆
      array64 (w + BitVec.ofNat 64 (8 * n0)) l1 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) l2 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) l3 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3))) l4 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3 + n4))) l5) =
      array64 w (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5) := by
  rw [array64_append, array64_append, array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, h3, h4, sep_assoc]

private theorem list_set12_eq (xs : List (BitVec 64))
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) (hlen : 12 ≤ xs.length) :
    ((((((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7
      v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11) =
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] ++ xs.drop 12 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,
    _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | (simp at hlen)

private theorem lia_check_bn_init_meta {Γ : Env} {Q : Post [i64]} {X : XPost}
    {work v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64}
    {ms0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hms0 : ms0.length = 16) (hm : (array64 work ms0 ⋆ R) m)
    (hk : ∀ m', (array64 work ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] ++ ms0.drop 12) ⋆
      R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun a0 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a0.fst, ()) } fun p0 =>
      Expr.store (t := i64) (Arg.var v0) (Arg.var p0.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 1, Arg.imm 8, ()) } fun a1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a1.fst, ()) } fun p1 =>
      Expr.store (t := i64) (Arg.var v1) (Arg.var p1.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 2, Arg.imm 8, ()) } fun a2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a2.fst, ()) } fun p2 =>
      Expr.store (t := i64) (Arg.var v2) (Arg.var p2.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 3, Arg.imm 8, ()) } fun a3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a3.fst, ()) } fun p3 =>
      Expr.store (t := i64) (Arg.var v3) (Arg.var p3.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 4, Arg.imm 8, ()) } fun a4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a4.fst, ()) } fun p4 =>
      Expr.store (t := i64) (Arg.var v4) (Arg.var p4.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 5, Arg.imm 8, ()) } fun a5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a5.fst, ()) } fun p5 =>
      Expr.store (t := i64) (Arg.var v5) (Arg.var p5.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 6, Arg.imm 8, ()) } fun a6 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a6.fst, ()) } fun p6 =>
      Expr.store (t := i64) (Arg.var v6) (Arg.var p6.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 7, Arg.imm 8, ()) } fun a7 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a7.fst, ()) } fun p7 =>
      Expr.store (t := i64) (Arg.var v7) (Arg.var p7.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 8, Arg.imm 8, ()) } fun a8 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a8.fst, ()) } fun p8 =>
      Expr.store (t := i64) (Arg.var v8) (Arg.var p8.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 9, Arg.imm 8, ()) } fun a9 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a9.fst, ()) } fun p9 =>
      Expr.store (t := i64) (Arg.var v9) (Arg.var p9.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 10, Arg.imm 8, ()) } fun a10 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a10.fst, ()) } fun p10 =>
      Expr.store (t := i64) (Arg.var v10) (Arg.var p10.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 11, Arg.imm 8, ()) } fun a11 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var work, Arg.var a11.fst, ()) } fun p11 =>
      Expr.store (t := i64) (Arg.var v11) (Arg.var p11.fst) k)))))))))))) m := by
  sym =>
    fsteps
    · tactic =>
        rename_i m1 mp1 mp1Eq hmp1 hm1 m2 mp2 mp2Eq hmp2 hm2 m3 mp3 mp3Eq hmp3 hm3
          m4 mp4 mp4Eq hmp4 hm4 m5 mp5 mp5Eq hmp5 hm5 m6 mp6 mp6Eq hmp6 hm6
          m7 mp7 mp7Eq hmp7 hm7 m8 mp8 mp8Eq hmp8 hm8 m9 mp9 mp9Eq hmp9 hm9
          m10 mp10 mp10Eq hmp10 hm10 m11 mp11 mp11Eq hmp11 hm11
          m12 mp12 mp12Eq hmp12 hm12
        have heq : mp12 = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] ++ ms0.drop 12 := by
          rw [mp12Eq, mp11Eq, mp10Eq, mp9Eq, mp8Eq, mp7Eq, mp6Eq, mp5Eq, mp4Eq, mp3Eq,
            mp2Eq, mp1Eq]
          exact list_set12_eq ms0 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 (by omega)
        rw [heq] at hm12
        exact hk m12 hm12

/-- Static Mode 1 configuration tuple matching `meta[0,2,4,5,6,7,8,9]`. -/
private structure BnCfgBv where
  nVars : BitVec 64
  maxFacts : BitVec 64
  maxDepth : BitVec 64
  maxLimbs : BitVec 64
  ss : BitVec 64
  fstr : BitVec 64
  cap : BitVec 64
  astr : BitVec 64

private def BnCfgBv.Matches (c : BnCfgBv) (ms : List (BitVec 64)) : Prop :=
  ms.length = 16 ∧
  ms.getD 0 0#64 = c.nVars ∧ ms.getD 2 0#64 = c.maxFacts ∧
  ms.getD 4 0#64 = c.maxDepth ∧ ms.getD 5 0#64 = c.maxLimbs ∧
  ms.getD 6 0#64 = c.ss ∧ ms.getD 7 0#64 = c.fstr ∧
  ms.getD 8 0#64 = c.cap ∧ ms.getD 9 0#64 = c.astr

private theorem BnCfgBv.matches_of_same {c : BnCfgBv} {ms ms' : List (BitVec 64)}
    (hm : c.Matches ms) (hs : BnMetaSameCfg ms ms') : c.Matches ms' :=
  ⟨hs.1, by rw [hs.2.1, hm.2.1], by rw [hs.2.2.1, hm.2.2.1],
    by rw [hs.2.2.2.1, hm.2.2.2.1], by rw [hs.2.2.2.2.1, hm.2.2.2.2.1],
    by rw [hs.2.2.2.2.2.1, hm.2.2.2.2.2.1], by rw [hs.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.1],
    by rw [hs.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1],
    by rw [hs.2.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2]⟩

private def BnCfgBv.Valid (c : BnCfgBv) : Prop :=
  1 ≤ c.maxLimbs.toNat ∧ c.maxLimbs.toNat ≤ 64 ∧
  c.nVars.toNat ≤ 4096 ∧ c.maxFacts.toNat ≤ 4096 ∧ c.maxDepth.toNat ≤ 256 ∧
  1 ≤ c.maxFacts.toNat ∧ 1 ≤ c.maxDepth.toNat ∧
  c.ss.toNat = c.maxLimbs.toNat + 2 ∧
  c.fstr.toNat = 1 + (c.nVars.toNat + 2) * c.ss.toNat ∧
  c.cap.toNat = 2 * c.maxLimbs.toNat + 2 ∧
  c.astr.toNat = 2 * (c.cap.toNat + 1)

private theorem BnCfgBv.toMetaCfg {c : BnCfgBv} {ms : List (BitVec 64)}
    (hv : c.Valid) (hm : c.Matches ms) : BnMetaCfg ms := by
  rcases hm with ⟨hl, h0, h2, h4, h5, h6, h7, h8, h9⟩
  unfold BnMetaCfg; dsimp only
  rw [h0, h2, h4, h5, h6, h7, h8, h9]
  exact ⟨hl, hv⟩

/-- State bundle passed across one iteration of `lia_check_bn`'s replay loop. -/
private def BnStepPost (cert work factsP bstackP accP tmpP : BitVec 64)
    (cs : List (BitVec 64)) (R : Mem 64 → Prop) (cfg : BnCfgBv) (offPrev : Nat)
    (hyps : List LiaHyp) : BitVec 64 × PUnit → Mem 64 → Prop :=
  fun ⟨st, ()⟩ m' =>
    let fWords := cfg.maxFacts.toNat * cfg.fstr.toNat
    let bWords := cfg.maxDepth.toNat * (cfg.fstr.toNat + 1)
    let aWords := (cfg.nVars.toNat + 1) * cfg.astr.toNat
    let tWords := 6 * (cfg.cap.toNat + 2)
    ∃ ms' fs' bs' as' ts',
      (st = 0#64 ∨ st = 1#64) ∧
      ms'.length = 16 ∧ fs'.length = fWords ∧ bs'.length = bWords ∧
      as'.length = aWords ∧ ts'.length = tWords ∧
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' ∧
      (st = 1#64 →
        cfg.Matches ms' ∧
        (ms'.getD 1 0#64).toNat ≤ cfg.maxFacts.toNat ∧
        (ms'.getD 3 0#64).toNat ≤ cfg.maxDepth.toNat ∧
        offPrev + 1 ≤ (ms'.getD 10 0#64).toNat ∧
        (ms'.getD 10 0#64).toNat ≤ cs.length ∧
        (∀ i, i < (ms'.getD 1 0#64).toNat →
          bnFactSlotsWf fs' cfg.nVars.toNat cfg.maxLimbs.toNat
            cfg.ss.toNat cfg.fstr.toNat i) ∧
        (∀ j, j < (ms'.getD 3 0#64).toNat →
          bnFrameSlotsWf bs' cfg.nVars.toNat cfg.maxLimbs.toNat
            cfg.ss.toNat cfg.fstr.toNat j) ∧
        BnBStackBounds bs' cfg.fstr.toNat (ms'.getD 1 0#64).toNat (ms'.getD 3 0#64).toNat ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx ms' fs' bs')

private theorem lia_check_bn_acc_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fn : String} (hFn : Γ.Has fn liaStepBnAccSpec)
    {cert cwords work factsP bstackP accP tmpP : BitVec 64}
    {cfg : BnCfgBv} {cs mp1 fsW bsW asW tsW : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} {offPrev : Nat} {hyps : List LiaHyp} {J : Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hval : cfg.Valid) (hmat : cfg.Matches mp1)
    (hfl : fsW.length = cfg.maxFacts.toNat * cfg.fstr.toNat)
    (hbl : bsW.length = cfg.maxDepth.toNat * (cfg.fstr.toNat + 1))
    (hal : asW.length = (cfg.nVars.toNat + 1) * cfg.astr.toNat)
    (htl : tsW.length = 6 * (cfg.cap.toNat + 2))
    (hnf : (mp1.getD 1 0#64).toNat ≤ cfg.maxFacts.toNat)
    (hsp : (mp1.getD 3 0#64).toNat ≤ cfg.maxDepth.toNat)
    (hoff : (mp1.getD 10 0#64).toNat = offPrev + 1) (hoffLe : offPrev + 1 ≤ cs.length)
    (hFwf : ∀ i, i < (mp1.getD 1 0#64).toNat →
      bnFactSlotsWf fsW cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat i)
    (hBwf : ∀ j, j < (mp1.getD 3 0#64).toNat →
      bnFrameSlotsWf bsW cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat j)
    (hBs : BnBStackBounds bsW cfg.fstr.toNat (mp1.getD 1 0#64).toNat (mp1.getD 3 0#64).toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx mp1 fsW bsW)
    (hm1 : (array64 cert cs ⋆ array64 work mp1 ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP tsW ⋆ R) m1)
    (hJ : ∀ p m', BnStepPost cert work factsP bstackP accP tmpP cs R cfg offPrev hyps p m' →
      J p m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
          Arg.var tmpP, ())
        fun r => Expr.jump J (Arg.var r.fst, ())) m1 := by
  have hmCfg := cfg.toMetaCfg hval hmat
  rcases hmat with ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  apply wp_call_of_spec; apply hFn
  dsimp only [liaStepBnAccSpec, vals, Tup.map, Arg.val]
  refine ⟨cs, mp1, fsW, asW, tsW, array64 bstackP bsW ⋆ R,
    hcw, hcsLt, hmCfg, by rw [hm2]; exact hnf, by omega,
    by rw [hfl, hm2, hm7], by rw [hal, hm0, hm9], by rw [htl, hm8],
    fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi,
    by framecalc, ?_⟩
  intro ret ms' fs' as' ts' m' hret hml' hfl' hal' htl' hm' hok
  refine hJ (ret, ()) m' ⟨ms', fs', bsW, as', ts', hret, hml',
    by omega, hbl, by omega, by omega, by framecalc, fun hr1 => ?_⟩
  have ⟨hsame', hsp', hnf', hmax', hoff1, hoff2, hpre', hfwf', hsnd'⟩ := hok hr1
  have hmat' := cfg.matches_of_same ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩ hsame'
  refine ⟨hmat', by rw [hnf', ← hm2]; exact hmax', by rw [hsp']; exact hsp,
    by omega, hoff2,
    fun i hi => by rw [hnf'] at hi; have h1 := hfwf' i hi; rwa [hm0, hm5, hm6, hm7] at h1,
    fun j hj => hBwf j (by rw [← hsp']; exact hj),
    ⟨fun j hj => by have := hBs.1 j (by rw [← hsp']; exact hj); omega,
      fun j k hjk hk => hBs.2 j k hjk (by rw [← hsp']; exact hk)⟩,
    fun ctx hh => BnSemInv_append_fact ctx mp1 ms' fsW fs' bsW hsame' hsp' hnf' hmax'
      hpre' hfwf' (hsnd' ctx) (hInv ctx hh)⟩

private theorem lia_check_bn_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec)
    {cert cwords work factsP bstackP accP tmpP op : BitVec 64}
    {cfg : BnCfgBv} {cs mp1 fsW bsW asW tsW : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} {offPrev : Nat} {hyps : List LiaHyp} {Jst : Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hval : cfg.Valid) (hmat : cfg.Matches mp1)
    (hfl : fsW.length = cfg.maxFacts.toNat * cfg.fstr.toNat)
    (hbl : bsW.length = cfg.maxDepth.toNat * (cfg.fstr.toNat + 1))
    (hal : asW.length = (cfg.nVars.toNat + 1) * cfg.astr.toNat)
    (htl : tsW.length = 6 * (cfg.cap.toNat + 2))
    (hnf : (mp1.getD 1 0#64).toNat ≤ cfg.maxFacts.toNat)
    (hsp : (mp1.getD 3 0#64).toNat ≤ cfg.maxDepth.toNat)
    (hoff : (mp1.getD 10 0#64).toNat = offPrev + 1) (hoffLe : offPrev + 1 ≤ cs.length)
    (hFwf : ∀ i, i < (mp1.getD 1 0#64).toNat →
      bnFactSlotsWf fsW cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat i)
    (hBwf : ∀ j, j < (mp1.getD 3 0#64).toNat →
      bnFrameSlotsWf bsW cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat j)
    (hBs : BnBStackBounds bsW cfg.fstr.toNat (mp1.getD 1 0#64).toNat (mp1.getD 3 0#64).toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx mp1 fsW bsW)
    (hm1 : (array64 cert cs ⋆ array64 work mp1 ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP tsW ⋆ R) m1)
    (hFail : Q (0#64, ()) m1)
    (hWin : ∀ (ms' fs' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fsW.length → ts'.length = tsW.length →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP ts' ⋆ R) m' →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m')
    (hJst : ∀ p m', BnStepPost cert work factsP bstackP accP tmpP cs R cfg offPrev hyps p m' →
      Jst p m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var op, Arg.imm 1, ()) } fun p1 =>
      Expr.jnz (Arg.var p1.fst)
        (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lia_farkas_bn"
          (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
            Arg.var tmpP, ())
          fun r => Expr.jump Jst (Arg.var r.fst, ()))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun p => Expr.jump Jst (Arg.var p.fst, ())) Blocks.nil)
          fun J2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var op, Arg.imm 2, ()) } fun p2 =>
            Expr.jnz (Arg.var p2.fst)
              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_ceildiv_bn"
                (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var tmpP, ())
                fun r => Expr.jump J2.fst (Arg.var r.fst, ()))
              (Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun p => Expr.jump J2.fst (Arg.var p.fst, ())) Blocks.nil)
                fun J3 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var op, Arg.imm 3, ()) } fun p3 =>
                  Expr.jnz (Arg.var p3.fst)
                    (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                      "lia_dvdcomb_bn"
                      (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
                        Arg.var tmpP, ())
                      fun r => Expr.jump J3.fst (Arg.var r.fst, ()))
                    (Expr.group (sig := [[i64]])
                      (fun _ => Blocks.cons (fun p => Expr.jump J3.fst (Arg.var p.fst, ()))
                        Blocks.nil)
                      fun J4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var op, Arg.imm 4, ()) } fun p4 =>
                        Expr.jnz (Arg.var p4.fst)
                          (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                            "lia_dvdtight_bn"
                            (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                              Arg.var accP, Arg.var tmpP, ())
                            fun r => Expr.jump J4.fst (Arg.var r.fst, ()))
                          (Expr.group (sig := [[i64]])
                            (fun _ => Blocks.cons (fun p => Expr.jump J4.fst (Arg.var p.fst, ()))
                              Blocks.nil)
                            fun J5 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                  args := (Arg.var op, Arg.imm 5, ()) } fun p5 =>
                              Expr.jnz (Arg.var p5.fst)
                                (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                  "lia_branch_bn"
                                  (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                    Arg.var bstackP, Arg.var tmpP, ())
                                  fun r => Expr.jump J5.fst (Arg.var r.fst, ()))
                                (Expr.let_
                                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                    args := (Arg.var op, Arg.imm 6, ()) } fun p6 =>
                                Expr.jnz (Arg.var p6.fst)
                                  (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                    "lia_unsat_bn"
                                    (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                      Arg.var bstackP, Arg.var tmpP, ())
                                    fun r =>
                                      Expr.let_
                                        { sig := [i64, i64],
                                          code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                          args := (Arg.var r.fst, Arg.imm 2, ()) } fun p2' =>
                                      Expr.jnz (Arg.var p2'.fst)
                                        (Expr.ret (Arg.imm (t := i64) 1, ()))
                                        (Expr.jump J5.fst (Arg.var r.fst, ())))
                                  (Expr.ret (Arg.imm (t := i64) 0, ())))))))) m1 := by
  have hmCfg := cfg.toMetaCfg hval hmat
  rcases hmat with ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  have hmat' : cfg.Matches mp1 := ⟨hml, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
  let Post := BnStepPost cert work factsP bstackP accP tmpP cs R cfg offPrev hyps
  sym =>
    fsteps_nogrp
    · tactic =>
        exact lia_check_bn_acc_call hFarkas hcw hcsLt hval hmat' hfl hbl hal htl
          hnf hsp hoff hoffLe hFwf hBwf hBs hInv hm1 hJst
    · tactic =>
        refine wp_join_tup _ _ Post hJst ?_
        intro J2 hJ2
        sym =>
          fsteps_nogrp
          · tactic =>
              apply wp_call_of_spec; apply hCeil
              dsimp only [liaCeilDivBnSpec, vals, Tup.map, Arg.val]
              refine ⟨cs, mp1, fsW, tsW, array64 bstackP bsW ⋆ array64 accP asW ⋆ R,
                hcw, hcsLt, hmCfg, by rw [hm2]; exact hnf, by omega,
                by rw [hfl, hm2, hm7], by rw [htl, hm8],
                fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi,
                by framecalc, ?_⟩
              intro ret ms' fs' ts' m' hret hml' hfl' htl' hm' hok
              refine hJ2 (ret, ()) m' ⟨ms', fs', bsW, asW, ts', hret, hml',
                by omega, hbl, hal, by omega, by framecalc, fun hr1 => ?_⟩
              have ⟨hsame', hsp', hnf', hmax', hoff1, hoff2, hpre', hfwf', hsnd'⟩ := hok hr1
              refine ⟨cfg.matches_of_same hmat' hsame', by rw [hnf', ← hm2]; exact hmax',
                by rw [hsp']; exact hsp, by omega, hoff2,
                fun i hi => by
                  rw [hnf'] at hi; have h1 := hfwf' i hi; rwa [hm0, hm5, hm6, hm7] at h1,
                fun j hj => hBwf j (by rw [← hsp']; exact hj),
                ⟨fun j hj => by have := hBs.1 j (by rw [← hsp']; exact hj); omega,
                  fun j k hjk hk => hBs.2 j k hjk (by rw [← hsp']; exact hk)⟩,
                fun ctx hh => BnSemInv_append_fact ctx mp1 ms' fsW fs' bsW hsame' hsp' hnf' hmax'
                  hpre' hfwf' (hsnd' ctx) (hInv ctx hh)⟩
          · tactic =>
              refine wp_join_tup _ _ Post hJ2 ?_
              intro J3 hJ3
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact lia_check_bn_acc_call hDvdComb hcw hcsLt hval hmat' hfl hbl hal htl
                      hnf hsp hoff hoffLe hFwf hBwf hBs hInv hm1 hJ3
                · tactic =>
                    refine wp_join_tup _ _ Post hJ3 ?_
                    intro J4 hJ4
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact lia_check_bn_acc_call hDvdTight hcw hcsLt hval hmat' hfl hbl hal htl
                            hnf hsp hoff hoffLe hFwf hBwf hBs hInv hm1 hJ4
                      · tactic =>
                          refine wp_join_tup _ _ Post hJ4 ?_
                          intro J5 hJ5
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                apply wp_call_of_spec; apply hBranch
                                dsimp only [liaBranchBnSpec, vals, Tup.map, Arg.val]
                                refine ⟨cs, mp1, fsW, bsW, tsW, array64 accP asW ⋆ R,
                                  hcw, hcsLt, hmCfg, by rw [hm2]; exact hnf, by rw [hm4]; exact hsp,
                                  by omega, by rw [hfl, hm2, hm7], by rw [hbl, hm4, hm7],
                                  by rw [htl, hm8],
                                  fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi,
                                  fun j hj => by rw [hm0, hm5, hm6, hm7]; exact hBwf j hj,
                                  by framecalc, ?_⟩
                                intro ret ms' fs' bs' ts' m' hret hml' hfl' hbl' htl' hm' hok
                                refine hJ5 (ret, ()) m' ⟨ms', fs', bs', asW, ts', hret, hml',
                                  by omega, by omega, hal, by omega, by framecalc, fun hr1 => ?_⟩
                                have ⟨hsame', hnf', hmax', hsp', hmd', hoff1, hoff2,
                                  hfwf', hbwf', hBs', hInv'⟩ := hok hr1
                                refine ⟨cfg.matches_of_same hmat' hsame',
                                  by rw [hnf', ← hm2]; exact hmax',
                                  by rw [hsp', ← hm4]; exact hmd',
                                  by omega, hoff2,
                                  fun i hi => by
                                    rw [hnf'] at hi; have h1 := hfwf' i hi
                                    rwa [hm0, hm5, hm6, hm7] at h1,
                                  fun j hj => by
                                    rw [hsp'] at hj; have h1 := hbwf' j hj
                                    rwa [hm0, hm5, hm6, hm7] at h1,
                                  ?_, fun ctx hh => hInv' ctx (hInv ctx hh)⟩
                                rw [hnf', hsp']
                                have hBsIn : BnBStackBounds bsW (mp1.getD 7 0#64).toNat
                                    (mp1.getD 1 0#64).toNat (mp1.getD 3 0#64).toNat := by
                                  rw [hm7]; exact hBs
                                have h1 := hBs' hBsIn
                                rwa [hm7] at h1
                            · tactic =>
                                apply wp_call_of_spec; apply hUnsat
                                dsimp only [liaUnsatBnSpec, vals, Tup.map, Arg.val]
                                refine ⟨cs, mp1, fsW, bsW, tsW, array64 accP asW ⋆ R,
                                  hcw, hcsLt, hmCfg, by rw [hm2]; exact hnf, by rw [hm4]; exact hsp,
                                  by omega, by rw [hfl, hm2, hm7], by rw [hbl, hm4, hm7],
                                  by rw [htl, hm8],
                                  fun i hi => by rw [hm0, hm5, hm6, hm7]; exact hFwf i hi,
                                  fun j hj => by rw [hm0, hm5, hm6, hm7]; exact hBwf j hj,
                                  by rw [hm7]; exact hBs,
                                  by framecalc, ?_⟩
                                intro ret ms' fs' ts' m' hret hml' hfl' htl' hm' hpop hroot
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have hr2 : ret = 2#64 := by assumption
                                      exact hWin ms' fs' ts' m' hml' hfl' htl' (by framecalc)
                                        (fun ctx hh => hroot hr2 ctx (hInv ctx hh))
                                  · tactic =>
                                      have hne2 : ret ≠ 2#64 := by assumption
                                      have hret01 : ret = 0#64 ∨ ret = 1#64 := by
                                        rcases hret with rfl | rfl | rfl
                                        · exact Or.inl rfl
                                        · exact Or.inr rfl
                                        · exact absurd rfl hne2
                                      refine hJ5 (ret, ()) m' ⟨ms', fs', bsW, asW, ts',
                                        hret01, hml', by omega, hbl, hal, by omega,
                                        by framecalc, fun hr1 => ?_⟩
                                      have ⟨hsame', hnf', hsp', hoff1, hoff2, hfwf', hBs', hInv'⟩ :=
                                        hpop hr1
                                      refine ⟨cfg.matches_of_same hmat' hsame',
                                        by rw [hm2] at hnf'; exact hnf',
                                        by omega, by omega, hoff2,
                                        fun i hi => by
                                          have h1 := hfwf' i hi
                                          rwa [hm0, hm5, hm6, hm7] at h1,
                                        fun j hj => hBwf j (by omega),
                                        by rwa [hm7] at hBs',
                                        fun ctx hh => hInv' ctx (hInv ctx hh)⟩
                            · tactic => exact hFail

/-! ## 2. Replay Loop (`lia_check_bn_loop`) & `lia_check_bn_wp` -/

private theorem lia_check_bn_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec)
    {cert cwords work factsP bstackP accP tmpP : BitVec 64}
    {cfg : BnCfgBv} {cs ms0 fs0 bs0 as0 ts0 : List (BitVec 64)} {R : Mem 64 → Prop}
    {m0 : Mem 64} {hyps : List LiaHyp}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hval : cfg.Valid) (hmat0 : cfg.Matches ms0)
    (hfl0 : fs0.length = cfg.maxFacts.toNat * cfg.fstr.toNat)
    (hbl0 : bs0.length = cfg.maxDepth.toNat * (cfg.fstr.toNat + 1))
    (hal0 : as0.length = (cfg.nVars.toNat + 1) * cfg.astr.toNat)
    (htl0 : ts0.length = 6 * (cfg.cap.toNat + 2))
    (hnf0 : (ms0.getD 1 0#64).toNat ≤ cfg.maxFacts.toNat)
    (hsp0 : (ms0.getD 3 0#64).toNat ≤ cfg.maxDepth.toNat)
    (hoff0 : (ms0.getD 10 0#64).toNat ≤ cs.length)
    (hFwf0 : ∀ i, i < (ms0.getD 1 0#64).toNat →
      bnFactSlotsWf fs0 cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat i)
    (hBwf0 : ∀ j, j < (ms0.getD 3 0#64).toNat →
      bnFrameSlotsWf bs0 cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat j)
    (hBs0 : BnBStackBounds bs0 cfg.fstr.toNat (ms0.getD 1 0#64).toNat (ms0.getD 3 0#64).toNat)
    (hInv0 : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx ms0 fs0 bs0)
    (hm0 : (array64 cert cs ⋆ array64 work ms0 ⋆ array64 factsP fs0 ⋆
      array64 bstackP bs0 ⋆ array64 accP as0 ⋆ array64 tmpP ts0 ⋆ R) m0)
    (hFail : ∀ ms' fs' bs' as' ts' m',
      ms'.length = 16 → fs'.length = fs0.length → bs'.length = bs0.length →
      as'.length = as0.length → ts'.length = ts0.length →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' → Q (0#64, ()) m')
    (hWin : ∀ ms' fs' bs' as' ts' m',
      ms'.length = 16 → fs'.length = fs0.length → bs'.length = bs0.length →
      as'.length = as0.length → ts'.length = ts0.length →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun Jw =>
          Blocks.cons
            (fun _ =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.imm 10, Arg.imm 8, ()) } fun p0 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var work, Arg.var p0.fst, ()) } fun p1 =>
              Expr.load i64 (Arg.var p1.fst) fun ld0 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var ld0, Arg.var cwords, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 10, Arg.imm 8, ()) } fun q0 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var work, Arg.var q0.fst, ()) } fun q1 =>
                Expr.load i64 (Arg.var q1.fst) fun ldOff =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var ldOff, Arg.imm 8, ()) } fun q2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var cert, Arg.var q2.fst, ()) } fun q3 =>
                Expr.load i64 (Arg.var q3.fst) fun ldOp =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 10, Arg.imm 8, ()) } fun q4 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var work, Arg.var q4.fst, ()) } fun q5 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var ldOff, Arg.imm 1, ()) } fun q6 =>
                Expr.store (t := i64) (Arg.var q6.fst) (Arg.var q5.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons
                      (fun pst =>
                        Expr.let_
                          { sig := [i64, i64],
                            code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var pst.fst, Arg.imm 0, ()) } fun pz =>
                        Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                          (Expr.jump Jw.fst ()))
                      Blocks.nil)
                  fun Jst =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var ldOp, Arg.imm 1, ()) } fun r1 =>
                    Expr.jnz (Arg.var r1.fst)
                      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                        "lia_farkas_bn"
                        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
                          Arg.var tmpP, ())
                        fun r => Expr.jump Jst.fst (Arg.var r.fst, ()))
                      (Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun p => Expr.jump Jst.fst (Arg.var p.fst, ()))
                          Blocks.nil)
                        fun J2 =>
                          Expr.let_
                            { sig := [i64, i64],
                              code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                              args := (Arg.var ldOp, Arg.imm 2, ()) } fun r2 =>
                          Expr.jnz (Arg.var r2.fst)
                            (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                              "lia_ceildiv_bn"
                              (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                Arg.var tmpP, ())
                              fun r => Expr.jump J2.fst (Arg.var r.fst, ()))
                            (Expr.group (sig := [[i64]])
                              (fun _ => Blocks.cons (fun p => Expr.jump J2.fst (Arg.var p.fst, ()))
                                Blocks.nil)
                              fun J3 =>
                                Expr.let_
                                  { sig := [i64, i64],
                                    code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                    args := (Arg.var ldOp, Arg.imm 3, ()) } fun r3 =>
                                Expr.jnz (Arg.var r3.fst)
                                  (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                    "lia_dvdcomb_bn"
                                    (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                      Arg.var accP, Arg.var tmpP, ())
                                    fun r => Expr.jump J3.fst (Arg.var r.fst, ()))
                                  (Expr.group (sig := [[i64]])
                                    (fun _ => Blocks.cons
                                      (fun p => Expr.jump J3.fst (Arg.var p.fst, ())) Blocks.nil)
                                    fun J4 =>
                                      Expr.let_
                                        { sig := [i64, i64],
                                          code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                          args := (Arg.var ldOp, Arg.imm 4, ()) } fun r4 =>
                                      Expr.jnz (Arg.var r4.fst)
                                        (Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                          (bs := [i64]) "lia_dvdtight_bn"
                                          (Arg.var cert, Arg.var cwords, Arg.var work,
                                            Arg.var factsP, Arg.var accP, Arg.var tmpP, ())
                                          fun r => Expr.jump J4.fst (Arg.var r.fst, ()))
                                        (Expr.group (sig := [[i64]])
                                          (fun _ => Blocks.cons
                                            (fun p => Expr.jump J4.fst (Arg.var p.fst, ()))
                                            Blocks.nil)
                                          fun J5 =>
                                            Expr.let_
                                              { sig := [i64, i64],
                                                code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                args := (Arg.var ldOp, Arg.imm 5, ()) } fun r5 =>
                                            Expr.jnz (Arg.var r5.fst)
                                              (Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                                (bs := [i64]) "lia_branch_bn"
                                                (Arg.var cert, Arg.var cwords, Arg.var work,
                                                  Arg.var factsP, Arg.var bstackP,
                                                  Arg.var tmpP, ())
                                                fun r => Expr.jump J5.fst (Arg.var r.fst, ()))
                                              (Expr.let_
                                                { sig := [i64, i64],
                                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                  args := (Arg.var ldOp, Arg.imm 6, ()) } fun r6 =>
                                              Expr.jnz (Arg.var r6.fst)
                                                (Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                                  (bs := [i64]) "lia_unsat_bn"
                                                  (Arg.var cert, Arg.var cwords, Arg.var work,
                                                    Arg.var factsP, Arg.var bstackP,
                                                    Arg.var tmpP, ())
                                                  fun r =>
                                                    Expr.let_
                                                      { sig := [i64, i64],
                                                        code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                        args := (Arg.var r.fst, Arg.imm 2, ()) }
                                                      fun r2' =>
                                                    Expr.jnz (Arg.var r2'.fst)
                                                      (Expr.ret (Arg.imm (t := i64) 1, ()))
                                                      (Expr.jump J5.fst (Arg.var r.fst, ())))
                                                (Expr.ret (Arg.imm (t := i64) 0, ())))))))))
                (Expr.ret (Arg.imm (t := i64) 0, ())))
            Blocks.nil)
        fun Jw => Expr.jump Jw.fst ()) m0 := by
  let I_loop : Nat → Mem 64 → Prop :=
    fun offN mW =>
      ∃ (msW fsW bsW asW tsW : List (BitVec 64)),
        cfg.Matches msW ∧ fsW.length = fs0.length ∧ bsW.length = bs0.length ∧
        asW.length = as0.length ∧ tsW.length = ts0.length ∧
        (array64 cert cs ⋆ array64 work msW ⋆ array64 factsP fsW ⋆
          array64 bstackP bsW ⋆ array64 accP asW ⋆ array64 tmpP tsW ⋆ R) mW ∧
        (msW.getD 1 0#64).toNat ≤ cfg.maxFacts.toNat ∧
        (msW.getD 3 0#64).toNat ≤ cfg.maxDepth.toNat ∧
        (msW.getD 10 0#64).toNat = offN ∧ offN ≤ cs.length ∧
        (∀ i, i < (msW.getD 1 0#64).toNat →
          bnFactSlotsWf fsW cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat i) ∧
        (∀ j, j < (msW.getD 3 0#64).toNat →
          bnFrameSlotsWf bsW cfg.nVars.toNat cfg.maxLimbs.toNat cfg.ss.toNat cfg.fstr.toNat j) ∧
        BnBStackBounds bsW cfg.fstr.toNat (msW.getD 1 0#64).toNat (msW.getD 3 0#64).toNat ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx msW fsW bsW
  refine wp_while_record_mem (fun _ => ()) (fun offN => cs.length - offN) I_loop
    (fun Jw hJw => hJw (ms0.getD 10 0#64).toNat m0
      ⟨ms0, fs0, bs0, as0, ts0, hmat0, rfl, rfl, rfl, rfl, hm0,
        hnf0, hsp0, rfl, hoff0, hFwf0, hBwf0, hBs0, hInv0⟩) ?_
  rintro Jw offN mW ⟨msW, fsW, bsW, asW, tsW, hmatW, hflW, hblW, halW, htlW, hmW,
    hnfW, hspW, hoffEq, hoffW, hFwfW, hBwfW, hBsW, hInvW⟩ hWRec
  have hmlW : msW.length = 16 := hmatW.1
  have hmw10 : msW[80 / 8]'(by omega) = msW.getD 10 0#64 := by
    simp [List.getD_eq_getElem?_getD, hmlW]
  simp only [Blocks.get]
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i m1' mp1' mp1'Eq hmp1' hm1'
        have hoffLt : (msW.getD 10 0#64).toNat < cs.length := by
          have h : (msW[80 / 8]'(by omega)).toNat < cwords.toNat := by assumption
          rw [hmw10, hcw] at h; exact h
        have hoffLt58 : (msW.getD 10 0#64).toNat < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
        have hmp1Eq : mp1' = msW.set 10 (msW.getD 10 0#64 + 1#64) := by rw [mp1'Eq, hmw10]
        have hmp1Len : mp1'.length = 16 := by rw [hmp1Eq]; simp [hmlW]
        have hgetNe : ∀ k, k < 16 → k ≠ 10 → mp1'.getD k 0#64 = msW.getD k 0#64 := by
          intro k hk hne
          rw [hmp1Eq]
          simp [List.getD_eq_getElem?_getD, hmlW, hk, List.getElem_set_ne (Ne.symm hne)]
        have hmp1Mat : cfg.Matches mp1' := by
          refine ⟨hmp1Len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hgetNe 0 (by decide) (by decide)]; exact hmatW.2.1
          · rw [hgetNe 2 (by decide) (by decide)]; exact hmatW.2.2.1
          · rw [hgetNe 4 (by decide) (by decide)]; exact hmatW.2.2.2.1
          · rw [hgetNe 5 (by decide) (by decide)]; exact hmatW.2.2.2.2.1
          · rw [hgetNe 6 (by decide) (by decide)]; exact hmatW.2.2.2.2.2.1
          · rw [hgetNe 7 (by decide) (by decide)]; exact hmatW.2.2.2.2.2.2.1
          · rw [hgetNe 8 (by decide) (by decide)]; exact hmatW.2.2.2.2.2.2.2.1
          · rw [hgetNe 9 (by decide) (by decide)]; exact hmatW.2.2.2.2.2.2.2.2
        have hmp1_1 : mp1'.getD 1 0#64 = msW.getD 1 0#64 := hgetNe 1 (by decide) (by decide)
        have hmp1_3 : mp1'.getD 3 0#64 = msW.getD 3 0#64 := hgetNe 3 (by decide) (by decide)
        have hmp1_10 : (mp1'.getD 10 0#64).toNat = offN + 1 := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW]
          have h10 : msW[10]'(by omega) = msW.getD 10 0#64 := hmw10
          rw [h10, hoffEq, Nat.mod_eq_of_lt (by omega)]
        have hmp1Inv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → BnSemInv ctx mp1' fsW bsW := by
          intro ctx hh
          have h0 := hInvW ctx hh
          unfold BnSemInv at h0 ⊢; dsimp only at h0 ⊢
          rw [hgetNe 0 (by decide) (by decide), hmp1_1, hgetNe 2 (by decide) (by decide),
            hmp1_3, hgetNe 4 (by decide) (by decide), hgetNe 5 (by decide) (by decide),
            hgetNe 6 (by decide) (by decide), hgetNe 7 (by decide) (by decide)]
          exact h0
        refine wp_join_tup _ _ (BnStepPost cert work factsP bstackP accP tmpP cs R cfg offN hyps)
          ?_ ?_
        · rintro ⟨st, ⟨⟩⟩ m' ⟨ms', fs', bs', as', ts', hst, hml', hfl', hbl', hal', htl', hm', hok⟩
          sym =>
            fsteps_nogrp
            · tactic =>
                exact hFail ms' fs' bs' as' ts' m' hml' (by omega) (by omega) (by omega) (by omega)
                  hm'
            · tactic =>
                have hst1 : st = 1#64 := by
                  have hne : st ≠ 0#64 := by assumption
                  rcases hst with rfl | rfl
                  · exact absurd rfl hne
                  · rfl
                have ⟨hmat', hnf', hsp', h10l, h10u, hFwf', hBwf', hBs', hInv'⟩ := hok hst1
                refine hWRec (ms'.getD 10 0#64).toNat m' (by omega)
                  ⟨ms', fs', bs', as', ts', hmat', by omega, by omega, by omega, by omega, hm',
                    hnf', hsp', rfl, h10u, hFwf', hBwf', hBs', hInv'⟩
        · intro Jst hJst
          exact lia_check_bn_dispatch hFarkas hCeil hDvdComb hDvdTight hBranch hUnsat
            (tsW := tsW) hcw hcsLt hval hmp1Mat (by omega) (by omega) (by omega) (by omega)
            (by rw [hmp1_1]; exact hnfW) (by rw [hmp1_3]; exact hspW) hmp1_10 (by omega)
            (by rw [hmp1_1]; exact hFwfW) (by rw [hmp1_3]; exact hBwfW)
            (by rw [hmp1_1, hmp1_3]; exact hBsW) hmp1Inv (by framecalc)
            (hFail mp1' fsW bsW asW tsW m1' hmp1Len hflW hblW halW htlW (by framecalc))
            (fun ms' fs' ts' m' hml' hfl' htl' hm' hUns =>
              hWin ms' fs' bsW asW ts' m' hml' (by omega) hblW halW (by omega) hm' hUns)
            hJst
    · tactic => exact hFail msW fsW bsW asW tsW mW hmlW hflW hblW halW htlW hmW

private theorem lia_check_bn_after_init {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hLoad : Γ.Has "lia_load_prob_bn" liaLoadProbBnSpec)
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec)
    {prob pwords cert cwords work factsP bstackP accP tmpP : BitVec 64}
    {cfg : BnCfgBv} {nHypsBv : BitVec 64}
    {ps cs mp12 fs0 bs0 as0 ts0 : List (BitVec 64)} {R : Mem 64 → Prop} {m12 : Mem 64}
    (hpw : pwords.toNat = ps.length) (hps2 : 2 ≤ ps.length) (hpsLt : ps.length < 2 ^ 58)
    (hcw : cwords.toNat = cs.length) (hcs4 : 4 ≤ cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hmagic : (ps.getD 0 0#64).toNat % 2 ^ 32 = LIA_PROB_MAGIC)
    (hnvDiv : (ps.getD 0 0#64).toNat / 2 ^ 32 = cfg.nVars.toNat)
    (hnhEq : (ps.getD 1 0#64).toNat = nHypsBv.toNat)
    (hnhMf : nHypsBv.toNat ≤ cfg.maxFacts.toNat)
    (hval : cfg.Valid) (hmat : cfg.Matches mp12)
    (hmp12_1 : mp12.getD 1 0#64 = nHypsBv)
    (hmp12_3 : mp12.getD 3 0#64 = 0#64)
    (hmp12_10 : mp12.getD 10 0#64 = 4#64)
    (hfl0 : fs0.length = cfg.maxFacts.toNat * cfg.fstr.toNat)
    (hbl0 : bs0.length = cfg.maxDepth.toNat * (cfg.fstr.toNat + 1))
    (hal0 : as0.length = (cfg.nVars.toNat + 1) * cfg.astr.toNat)
    (htl0 : ts0.length = 6 * (cfg.cap.toNat + 2))
    (hm12 : (array64 prob ps ⋆ array64 cert cs ⋆ array64 work mp12 ⋆
      array64 factsP fs0 ⋆ array64 bstackP bs0 ⋆ array64 accP as0 ⋆ array64 tmpP ts0 ⋆ R) m12)
    (hFail : ∀ ms' fs' bs' as' ts' m',
      ms'.length = 16 → fs'.length = fs0.length → bs'.length = bs0.length →
      as'.length = as0.length → ts'.length = ts0.length →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' → Q (0#64, ()) m')
    (hWin : ∀ ms' fs' bs' as' ts' m' hyps,
      ms'.length = 16 → fs'.length = fs0.length → bs'.length = bs0.length →
      as'.length = as0.length → ts'.length = ts0.length →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆ R) m' →
      parseProbW ps = some (cfg.nVars.toNat, hyps) →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_load_prob_bn"
        (Arg.var prob, Arg.var pwords, Arg.var work, Arg.var factsP, Arg.var tmpP, ())
        fun ok =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var ok.fst, Arg.imm 0, ()) } fun pz =>
        Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
          (Expr.group (sig := [[]])
            (fun Jw =>
              Blocks.cons
                (fun _ =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.imm 10, Arg.imm 8, ()) } fun p0 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var work, Arg.var p0.fst, ()) } fun p1 =>
                  Expr.load i64 (Arg.var p1.fst) fun ld0 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var ld0, Arg.var cwords, ()) } fun pc =>
                  Expr.jnz (Arg.var pc.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.imm 10, Arg.imm 8, ()) } fun q0 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var work, Arg.var q0.fst, ()) } fun q1 =>
                    Expr.load i64 (Arg.var q1.fst) fun ldOff =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var ldOff, Arg.imm 8, ()) } fun q2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cert, Arg.var q2.fst, ()) } fun q3 =>
                    Expr.load i64 (Arg.var q3.fst) fun ldOp =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.imm 10, Arg.imm 8, ()) } fun q4 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var work, Arg.var q4.fst, ()) } fun q5 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ldOff, Arg.imm 1, ()) } fun q6 =>
                    Expr.store (t := i64) (Arg.var q6.fst) (Arg.var q5.fst)
                    (Expr.group (sig := [[i64]])
                      (fun _ =>
                        Blocks.cons
                          (fun pst =>
                            Expr.let_
                              { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var pst.fst, Arg.imm 0, ()) } fun pz' =>
                            Expr.jnz (Arg.var pz'.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                              (Expr.jump Jw.fst ()))
                          Blocks.nil)
                      fun Jst =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var ldOp, Arg.imm 1, ()) } fun r1 =>
                        Expr.jnz (Arg.var r1.fst)
                          (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                            "lia_farkas_bn"
                            (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                              Arg.var accP, Arg.var tmpP, ())
                            fun r => Expr.jump Jst.fst (Arg.var r.fst, ()))
                          (Expr.group (sig := [[i64]])
                            (fun _ => Blocks.cons (fun p => Expr.jump Jst.fst (Arg.var p.fst, ()))
                              Blocks.nil)
                            fun J2 =>
                              Expr.let_
                                { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                  args := (Arg.var ldOp, Arg.imm 2, ()) } fun r2 =>
                              Expr.jnz (Arg.var r2.fst)
                                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                  "lia_ceildiv_bn"
                                  (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                    Arg.var tmpP, ())
                                  fun r => Expr.jump J2.fst (Arg.var r.fst, ()))
                                (Expr.group (sig := [[i64]])
                                  (fun _ => Blocks.cons
                                    (fun p => Expr.jump J2.fst (Arg.var p.fst, ())) Blocks.nil)
                                  fun J3 =>
                                    Expr.let_
                                      { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                        args := (Arg.var ldOp, Arg.imm 3, ()) } fun r3 =>
                                    Expr.jnz (Arg.var r3.fst)
                                      (Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                        (bs := [i64]) "lia_dvdcomb_bn"
                                        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                          Arg.var accP, Arg.var tmpP, ())
                                        fun r => Expr.jump J3.fst (Arg.var r.fst, ()))
                                      (Expr.group (sig := [[i64]])
                                        (fun _ => Blocks.cons
                                          (fun p => Expr.jump J3.fst (Arg.var p.fst, ()))
                                          Blocks.nil)
                                        fun J4 =>
                                          Expr.let_
                                            { sig := [i64, i64],
                                              code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                              args := (Arg.var ldOp, Arg.imm 4, ()) } fun r4 =>
                                          Expr.jnz (Arg.var r4.fst)
                                            (Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                              (bs := [i64]) "lia_dvdtight_bn"
                                              (Arg.var cert, Arg.var cwords, Arg.var work,
                                                Arg.var factsP, Arg.var accP, Arg.var tmpP, ())
                                              fun r => Expr.jump J4.fst (Arg.var r.fst, ()))
                                            (Expr.group (sig := [[i64]])
                                              (fun _ => Blocks.cons
                                                (fun p => Expr.jump J4.fst (Arg.var p.fst, ()))
                                                Blocks.nil)
                                              fun J5 =>
                                                Expr.let_
                                                  { sig := [i64, i64],
                                                    code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                    args := (Arg.var ldOp, Arg.imm 5,
                                                      ()) } fun r5 =>
                                                Expr.jnz (Arg.var r5.fst)
                                                  (Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                                    (bs := [i64]) "lia_branch_bn"
                                                    (Arg.var cert, Arg.var cwords, Arg.var work,
                                                      Arg.var factsP, Arg.var bstackP,
                                                      Arg.var tmpP, ())
                                                    fun r => Expr.jump J5.fst (Arg.var r.fst, ()))
                                                  (Expr.let_
                                                    { sig := [i64, i64],
                                                      code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                      args := (Arg.var ldOp, Arg.imm 6, ()) }
                                                      fun r6 =>
                                                  Expr.jnz (Arg.var r6.fst)
                                                    (Expr.call
                                                      (as := [i64, i64, i64, i64, i64, i64])
                                                      (bs := [i64]) "lia_unsat_bn"
                                                      (Arg.var cert, Arg.var cwords, Arg.var work,
                                                        Arg.var factsP, Arg.var bstackP,
                                                        Arg.var tmpP, ())
                                                      fun r =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.cmp CmpOp.eq i64 Ty.bool
                                                              rfl,
                                                            args := (Arg.var r.fst, Arg.imm 2, ()) }
                                                          fun r2' =>
                                                        Expr.jnz (Arg.var r2'.fst)
                                                          (Expr.ret (Arg.imm (t := i64) 1, ()))
                                                          (Expr.jump J5.fst (Arg.var r.fst, ())))
                                                    (Expr.ret (Arg.imm (t := i64) 0, ())))))))))
                    (Expr.ret (Arg.imm (t := i64) 0, ())))
                Blocks.nil)
            fun Jw => Expr.jump Jw.fst ())) m12 := by
  have hmp12Cfg := cfg.toMetaCfg hval hmat
  apply wp_call_of_spec; apply hLoad
  dsimp only [liaLoadProbBnSpec, vals, Tup.map, Arg.val]
  refine ⟨ps, mp12, fs0, ts0, array64 cert cs ⋆ array64 bstackP bs0 ⋆ array64 accP as0 ⋆ R,
    hpw, hps2, hpsLt, hmagic, by rw [hmat.2.1]; exact hnvDiv, by rw [hmp12_1]; exact hnhEq,
    hmp12Cfg, by rw [hmp12_1, hmat.2.2.1]; exact hnhMf,
    by rw [hfl0, hmat.2.2.1, hmat.2.2.2.2.2.2.1],
    by rw [htl0, hmat.2.2.2.2.2.2.2.1],
    by framecalc, ?_⟩
  intro okLoad fsL tsL mL hokLoad hfsLLen htsLLen hmL hLoaded
  have hmL' : (array64 prob ps ⋆ array64 cert cs ⋆ array64 work mp12 ⋆
      array64 factsP fsL ⋆ array64 bstackP bs0 ⋆ array64 accP as0 ⋆
      array64 tmpP tsL ⋆ R) mL := by framecalc
  clear hmL
  sym =>
    fsteps_nogrp
    · tactic => exact hFail mp12 fsL bs0 as0 tsL mL hmat.1 hfsLLen rfl rfl htsLLen hmL'
    · tactic =>
        have hokL1 : okLoad = 1#64 := by
          have hne : okLoad ≠ 0#64 := by assumption
          rcases hokLoad with rfl | rfl
          · exact absurd rfl hne
          · rfl
        have ⟨hyps, hParse, _, hInitWf, hInitHolds⟩ := hLoaded hokL1
        have hParse' : parseProbW ps = some (cfg.nVars.toNat, hyps) := by
          rwa [hmat.2.1] at hParse
        have hInitWf' : ∀ i, i < nHypsBv.toNat →
            bnFactSlotsWf fsL cfg.nVars.toNat cfg.maxLimbs.toNat
              cfg.ss.toNat cfg.fstr.toNat i := by
          intro i hi
          have h1 := hInitWf i (by rw [hmp12_1]; exact hi)
          rwa [hmat.2.1, hmat.2.2.2.2.1, hmat.2.2.2.2.2.1, hmat.2.2.2.2.2.2.1] at h1
        refine lia_check_bn_loop hFarkas hCeil hDvdComb hDvdTight hBranch hUnsat
          (cfg := cfg) (ms0 := mp12) (fs0 := fsL) (bs0 := bs0) (as0 := as0) (ts0 := tsL)
          (R := array64 prob ps ⋆ R) hcw hcsLt hval hmat
          (by rw [hfsLLen, hfl0]) hbl0 hal0 (by rw [htsLLen, htl0])
          (by rw [hmp12_1]; exact hnhMf)
          (by rw [hmp12_3]; exact Nat.zero_le _)
          (by rw [hmp12_10]; exact hcs4)
          (by rw [hmp12_1]; exact hInitWf')
          (fun _ hj => by rw [hmp12_3] at hj; simp at hj)
          ⟨fun _ hj => by rw [hmp12_3] at hj; simp at hj,
           fun _ _ _ hk => by rw [hmp12_3] at hk; simp at hk⟩
          (fun ctx hHyps => by
            unfold BnSemInv; dsimp only
            rw [hmat.2.1, hmp12_1, hmat.2.2.1, hmp12_3, hmat.2.2.2.1, hmat.2.2.2.2.1,
              hmat.2.2.2.2.2.1, hmat.2.2.2.2.2.2.1]
            refine ⟨hInitWf', fun _ hj => by simp at hj,
              ⟨by rw [decodeBnBStack_length]; exact Nat.zero_le _,
                fun _ hj => by simp at hj, fun _ _ _ hj => by simp at hj⟩,
              Or.inl ?_⟩
            intro i hi
            rw [decodeBnFacts_getD _ _ _ _ _ _ (by omega)]
            have h1 := hInitHolds ctx hHyps i (by rw [hmp12_1]; exact hi)
            rwa [hmat.2.1, hmat.2.2.2.2.2.1, hmat.2.2.2.2.2.2.1] at h1)
          (by framecalc)
          (fun ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm' =>
            hFail ms' fs' bs' as' ts' m' hml' (by omega) hbl' hal' (by omega) (by framecalc))
          (fun ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm' hUns =>
            hWin ms' fs' bs' as' ts' m' hyps hml' (by omega) hbl' hal' (by omega)
              (by framecalc) hParse' hUns)

/-- WP soundness of `lia_check_bn`. -/
public theorem lia_check_bn_wp (Γ : Env)
    (hLoad : Γ.Has "lia_load_prob_bn" liaLoadProbBnSpec)
    (hFarkas : Γ.Has "lia_farkas_bn" liaStepBnAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_bn" liaCeilDivBnSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_bn" liaStepBnAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_bn" liaStepBnAccSpec)
    (hBranch : Γ.Has "lia_branch_bn" liaBranchBnSpec)
    (hUnsat : Γ.Has "lia_unsat_bn" liaUnsatBnSpec) :
    ∀ xs m Q X, liaCheckWordsSpec xs m Q X → Func.wp Γ lia_check_bn_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ m Q X
    ⟨ps, cs, ws, R, hpw, hcw, hww, hpsLt, hcsLt, hwsLt, hm, hQ⟩
  have hFailTop : ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun ws' m' hwl hm' =>
      hQ 0#64 ws' m' (Or.inl rfl) hwl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_check_bn_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic =>
        have hps2 : 2 ≤ ps.length := by
          have h : ¬ pwords.toNat < BitVec.toNat (2 : BitVec 64) := by assumption
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl; omega
        have hcs4 : 4 ≤ cs.length := by
          have h : ¬ cwords.toNat < BitVec.toNat (4 : BitVec 64) := by assumption
          have h4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl; omega
        let pw0 := ps[0]'(by omega)
        let nVarsBv := pw0 >>> 32#64
        let nHypsBv := ps[1]'(by omega)
        let maxFactsBv := cs[2]'(by omega)
        let param := cs[3]'(by omega)
        let maxLimbsBv := param &&& 0xffffffff#64
        let maxDepthBv := param >>> 32#64
        have hmagic : pw0.toNat % 2 ^ 32 = LIA_PROB_MAGIC := by
          have h : pw0 &&& (4294967295 : BitVec 64) = (826362188 : BitVec 64) := by assumption
          have h1 := congrArg BitVec.toNat h
          have h2 : (pw0 &&& (4294967295 : BitVec 64)).toNat = pw0.toNat % 2 ^ 32 := by
            rw [BitVec.toNat_and]
            have hm' : (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
            rw [hm', Nat.and_two_pow_sub_one_eq_mod]
          rw [h2] at h1; exact h1
        have hnvDiv : pw0.toNat / 2 ^ 32 = nVarsBv.toNat := by
          dsimp only [nVarsBv]; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hmlPos : 1 ≤ maxLimbsBv.toNat := by
          have h : maxLimbsBv ≠ 0#64 := by assumption
          bv_omega
        have hmlLe : maxLimbsBv.toNat ≤ 64 := by
          have h : ¬ (64#64 : BitVec 64).toNat < maxLimbsBv.toNat := by assumption
          have h6 : (64#64 : BitVec 64).toNat = 64 := rfl; omega
        have hnvLe : nVarsBv.toNat ≤ 4096 := by
          have h : ¬ (4096#64 : BitVec 64).toNat < nVarsBv.toNat := by assumption
          have h4 : (4096#64 : BitVec 64).toNat = 4096 := rfl; omega
        have hnhLe : nHypsBv.toNat ≤ 4096 := by
          have h : ¬ (4096#64 : BitVec 64).toNat < nHypsBv.toNat := by assumption
          have h4 : (4096#64 : BitVec 64).toNat = 4096 := rfl; omega
        have hmfLe : maxFactsBv.toNat ≤ 4096 := by
          have h : ¬ (4096#64 : BitVec 64).toNat < maxFactsBv.toNat := by assumption
          have h4 : (4096#64 : BitVec 64).toNat = 4096 := rfl; omega
        have hmdLe : maxDepthBv.toNat ≤ 256 := by
          have h : ¬ (256#64 : BitVec 64).toNat < maxDepthBv.toNat := by assumption
          have h2 : (256#64 : BitVec 64).toNat = 256 := rfl; omega
        have hnhMf : nHypsBv.toNat ≤ maxFactsBv.toNat := by
          have h : ¬ maxFactsBv.toNat < nHypsBv.toNat := by assumption
          omega
        have hmfPos : 1 ≤ maxFactsBv.toNat := by
          have h : maxFactsBv ≠ 0#64 := by assumption
          bv_omega
        have hmdPos : 1 ≤ maxDepthBv.toNat := by
          have h : maxDepthBv ≠ 0#64 := by assumption
          bv_omega
        let ssBv := maxLimbsBv + 2#64
        let fstrBv := 1#64 + (nVarsBv + 2#64) * ssBv
        let capBv := 2#64 * maxLimbsBv + 2#64
        let astrBv := 2#64 * (capBv + 1#64)
        have hssNat : ssBv.toNat = maxLimbsBv.toNat + 2 := by dsimp only [ssBv]; bv_omega
        have hfstrNat : fstrBv.toNat = 1 + (nVarsBv.toNat + 2) * ssBv.toNat := by
          dsimp only [fstrBv]; rw [BitVec.toNat_add, BitVec.toNat_mul]
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          have hn2 : (nVarsBv + 2#64).toNat = nVarsBv.toNat + 2 := by bv_omega
          have hmul : (nVarsBv.toNat + 2) * ssBv.toNat ≤ 4098 * 66 :=
            Nat.mul_le_mul (by omega) (by omega)
          rw [h1, hn2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hcapNat : capBv.toNat = 2 * maxLimbsBv.toNat + 2 := by dsimp only [capBv]; bv_omega
        have hastrNat : astrBv.toNat = 2 * (capBv.toNat + 1) := by dsimp only [astrBv]; bv_omega
        let cfg : BnCfgBv :=
          ⟨nVarsBv, maxFactsBv, maxDepthBv, maxLimbsBv, ssBv, fstrBv, capBv, astrBv⟩
        have hval : cfg.Valid :=
          ⟨hmlPos, hmlLe, hnvLe, hmfLe, hmdLe, hmfPos, hmdPos, hssNat, hfstrNat, hcapNat, hastrNat⟩
        let fWords := maxFactsBv.toNat * fstrBv.toNat
        let bWords := maxDepthBv.toNat * (fstrBv.toNat + 1)
        let aWords := (nVarsBv.toNat + 1) * astrBv.toNat
        let tWords := 6 * (capBv.toNat + 2)
        have hfstrLe : fstrBv.toNat ≤ 1 + 4098 * 66 := by
          rw [hfstrNat]; have := Nat.mul_le_mul (show nVarsBv.toNat + 2 ≤ 4098 by omega)
            (show ssBv.toNat ≤ 66 by omega); omega
        have hfwLe : fWords ≤ 4096 * (1 + 4098 * 66) :=
          Nat.mul_le_mul (by omega) hfstrLe
        have hbwLe : bWords ≤ 256 * (2 + 4098 * 66) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hawLe : aWords ≤ 4097 * 262 :=
          Nat.mul_le_mul (by omega) (by omega)
        have hfwBv : (maxFactsBv * fstrBv).toNat = fWords := by
          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
        have hbwBv : (maxDepthBv * (fstrBv + 1#64)).toNat = bWords := by
          have hs1 : (fstrBv + 1#64).toNat = fstrBv.toNat + 1 := by bv_omega
          rw [BitVec.toNat_mul, hs1, Nat.mod_eq_of_lt (by omega)]
        have hawBv : ((nVarsBv + 1#64) * astrBv).toNat = aWords := by
          have hn1 : (nVarsBv + 1#64).toNat = nVarsBv.toNat + 1 := by bv_omega
          rw [BitVec.toNat_mul, hn1, Nat.mod_eq_of_lt (by omega)]
        have htwBv : (6#64 * (capBv + 2#64)).toNat = tWords := by
          have hc2 : (capBv + 2#64).toNat = capBv.toNat + 2 := by bv_omega
          have h6 : (6#64 : BitVec 64).toNat = 6 := rfl
          rw [BitVec.toNat_mul, h6, hc2, Nat.mod_eq_of_lt (by omega)]
        have htotLe : 16 + fWords + bWords + aWords + tWords ≤ ws.length := by
          have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
          have h6 : BitVec.toNat (6 : BitVec 64) = 6 := rfl
          have h16 : BitVec.toNat (16 : BitVec 64) = 16 := rfl
          have hnot := hc
          have heq0 : ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) = nVarsBv := rfl
          have heq2 : cs[16 / 8]'(by omega) = maxFactsBv := rfl
          have heq3a : cs[24 / 8]'(by omega) &&& (4294967295 : BitVec 64) = maxLimbsBv := rfl
          have heq3b : cs[24 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) = maxDepthBv := rfl
          simp only [heq0, heq2, heq3a, heq3b, h1, h2, h6, h16] at hnot
          have hn2m : (nVarsBv.toNat + 2) % 2 ^ 64 = nVarsBv.toNat + 2 :=
            Nat.mod_eq_of_lt (by omega)
          have hml2m : (maxLimbsBv.toNat + 2) % 2 ^ 64 = ssBv.toNat := by
            rw [hssNat]; exact Nat.mod_eq_of_lt (by omega)
          have hn1m : (nVarsBv.toNat + 1) % 2 ^ 64 = nVarsBv.toNat + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hc1m : (2 * maxLimbsBv.toNat + 2 + 1) % 2 ^ 64 = capBv.toNat + 1 := by
            rw [hcapNat]; exact Nat.mod_eq_of_lt (by omega)
          have ha2m : (2 * (capBv.toNat + 1)) % 2 ^ 64 = astrBv.toNat := by
            rw [← hastrNat]; exact Nat.mod_eq_of_lt (by omega)
          have hc2m : (2 * maxLimbsBv.toNat + 2 + 2) % 2 ^ 64 = capBv.toNat + 2 := by
            rw [hcapNat]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hn2m, hml2m, hn1m, hc1m, ha2m, hc2m, ← hfstrNat] at hnot
          rw [Nat.mod_eq_of_lt (show fstrBv.toNat < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show fstrBv.toNat + 1 < 2 ^ 64 by omega)] at hnot
          change ¬ wwords.toNat < (16 + fWords + bWords + aWords + tWords) % 2 ^ 64 at hnot
          rw [Nat.mod_eq_of_lt (by omega)] at hnot
          omega
        let factsP := work + BitVec.ofNat 64 (8 * 16)
        let bstackP := work + BitVec.ofNat 64 (8 * (16 + fWords))
        let accP := work + BitVec.ofNat 64 (8 * (16 + fWords + bWords))
        let tmpP := work + BitVec.ofNat 64 (8 * (16 + fWords + bWords + aWords))
        let tailP := work + BitVec.ofNat 64 (8 * (16 + fWords + bWords + aWords + tWords))
        let tailL := ws.drop (16 + fWords + bWords + aWords + tWords)
        have hRejoin : ∀ (ms' fs' bs' as' ts' : List (BitVec 64)) (m' : Mem 64),
            ms'.length = 16 → fs'.length = fWords → bs'.length = bWords →
            as'.length = aWords → ts'.length = tWords →
            (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
              array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆
              array64 tailP tailL ⋆ R) m' →
            ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
              (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' := by
          intro ms' fs' bs' as' ts' m' hml hfl hbl hal htl hm'
          refine ⟨ms' ++ fs' ++ bs' ++ as' ++ ts' ++ tailL,
            by simp [tailL, hml, hfl, hbl, hal, htl]; omega, ?_⟩
          have h1 : ((array64 work ms' ⋆ array64 factsP fs' ⋆ array64 bstackP bs' ⋆
              array64 accP as' ⋆ array64 tmpP ts' ⋆ array64 tailP tailL) ⋆
              (array64 prob ps ⋆ array64 cert cs ⋆ R)) m' := by framecalc
          rw [array64_join6 work ms' fs' bs' as' ts' tailL hml hfl hbl hal htl] at h1
          clear hm'; framecalc
        have hFail6 : ∀ (ms' fs' bs' as' ts' : List (BitVec 64)) (m' : Mem 64),
            ms'.length = 16 → fs'.length = fWords → bs'.length = bWords →
            as'.length = aWords → ts'.length = tWords →
            (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
              array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tmpP ts' ⋆
              array64 tailP tailL ⋆ R) m' → Q (0#64, ()) m' := by
          intro ms' fs' bs' as' ts' m' hml hfl hbl hal htl hm'
          have ⟨ws', hwl, hmw'⟩ := hRejoin ms' fs' bs' as' ts' m' hml hfl hbl hal htl hm'
          exact hFailTop ws' m' hwl hmw'
        have hm6 : (array64 prob ps ⋆ array64 cert cs ⋆
            array64 work (ws.take 16) ⋆ array64 factsP ((ws.drop 16).take fWords) ⋆
            array64 bstackP ((ws.drop (16 + fWords)).take bWords) ⋆
            array64 accP ((ws.drop (16 + fWords + bWords)).take aWords) ⋆
            array64 tmpP ((ws.drop (16 + fWords + bWords + aWords)).take tWords) ⋆
            array64 tailP tailL ⋆ R) m := by
          have h1 : (array64 work ws ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m := by framecalc
          rw [array64_split6 work ws 16 fWords bWords aWords tWords htotLe] at h1
          clear hm; framecalc
        have hm0Len : (ws.take 16).length = 16 := List.length_take_of_le (by omega)
        have hf0Len : ((ws.drop 16).take fWords).length = fWords := by simp; omega
        have hb0Len : ((ws.drop (16 + fWords)).take bWords).length = bWords := by simp; omega
        have ha0Len : ((ws.drop (16 + fWords + bWords)).take aWords).length = aWords := by
          simp; omega
        have ht0Len : ((ws.drop (16 + fWords + bWords + aWords)).take tWords).length = tWords := by
          simp; omega
        have hfpEq : work + (16 : BitVec 64) * (8 : BitVec 64) = factsP := rfl
        have hbpEq : factsP + maxFactsBv * fstrBv * (8 : BitVec 64) = bstackP := by
          dsimp only [factsP, bstackP]; rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hfwBv, h8]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hapEq : bstackP + maxDepthBv * (fstrBv + 1#64) * (8 : BitVec 64) = accP := by
          dsimp only [bstackP, accP]; rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbwBv, h8]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have htpEq : accP + (nVarsBv + 1#64) * astrBv * (8 : BitVec 64) = tmpP := by
          dsimp only [accP, tmpP]; rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hawBv, h8]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        clear hm
        have hmWork : (array64 work (ws.take 16) ⋆
            (array64 prob ps ⋆ array64 cert cs ⋆
              array64 factsP ((ws.drop 16).take fWords) ⋆
              array64 bstackP ((ws.drop (16 + fWords)).take bWords) ⋆
              array64 accP ((ws.drop (16 + fWords + bWords)).take aWords) ⋆
              array64 tmpP ((ws.drop (16 + fWords + bWords + aWords)).take tWords) ⋆
              array64 tailP tailL ⋆ R)) m := by clear hm0Len; framecalc
        clear hm6
        -- Step the pointer calculations before `meta[0..11]` writes
        have hfpCall : work + (16 : BitVec 64) * (8 : BitVec 64) = factsP := hfpEq
        have hbpCall : work + (16 : BitVec 64) * (8 : BitVec 64) +
            cs[16 / 8]'(by omega) * ((1 : BitVec 64) +
              (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) + (2 : BitVec 64)) *
                ((cs[24 / 8]'(by omega) &&& (4294967295 : BitVec 64)) +
                  (2 : BitVec 64))) * (8 : BitVec 64) = bstackP := by
          change work + (16 : BitVec 64) * (8 : BitVec 64) +
            maxFactsBv * fstrBv * (8 : BitVec 64) = bstackP
          rw [hfpEq, hbpEq]
        have hapCall : bstackP +
            (cs[24 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat)) *
              (((1 : BitVec 64) +
                (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) + (2 : BitVec 64)) *
                  ((cs[24 / 8]'(by omega) &&& (4294967295 : BitVec 64)) +
                    (2 : BitVec 64))) + (1 : BitVec 64)) * (8 : BitVec 64) = accP := by
          change bstackP + maxDepthBv * (fstrBv + 1#64) * (8 : BitVec 64) = accP
          exact hapEq
        have htpCall : work + (16 : BitVec 64) * (8 : BitVec 64) +
            cs[16 / 8]'(by omega) * ((1 : BitVec 64) +
              (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) + (2 : BitVec 64)) *
                ((cs[24 / 8]'(by omega) &&& (4294967295 : BitVec 64)) + (2 : BitVec 64))) *
              (8 : BitVec 64) +
            (cs[24 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat)) *
              (((1 : BitVec 64) +
                (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) + (2 : BitVec 64)) *
                  ((cs[24 / 8]'(by omega) &&& (4294967295 : BitVec 64)) + (2 : BitVec 64))) +
                (1 : BitVec 64)) * (8 : BitVec 64) +
            (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) + (1 : BitVec 64)) *
              ((2 : BitVec 64) *
                (((2 : BitVec 64) * (cs[24 / 8]'(by omega) &&& (4294967295 : BitVec 64)) +
                  (2 : BitVec 64)) + (1 : BitVec 64))) * (8 : BitVec 64) = tmpP := by
          change work + (16 : BitVec 64) * (8 : BitVec 64) +
            maxFactsBv * fstrBv * (8 : BitVec 64) +
            maxDepthBv * (fstrBv + 1#64) * (8 : BitVec 64) +
            (nVarsBv + 1#64) * astrBv * (8 : BitVec 64) = tmpP
          rw [hfpEq, hbpEq, hapEq, htpEq]
        refine lia_check_bn_init_meta
          (v0 := nVarsBv) (v1 := nHypsBv) (v2 := maxFactsBv) (v3 := 0#64)
          (v4 := maxDepthBv) (v5 := maxLimbsBv) (v6 := ssBv) (v7 := fstrBv)
          (v8 := capBv) (v9 := astrBv) (v10 := 4#64) (v11 := 0#64)
          hm0Len hmWork ?_
        intro m12 hm12
        let mp12 := [nVarsBv, nHypsBv, maxFactsBv, 0#64, maxDepthBv, maxLimbsBv, ssBv, fstrBv,
          capBv, astrBv, 4#64, 0#64] ++ (ws.take 16).drop 12
        have hmp12Len : mp12.length = 16 := by simp [mp12, hm0Len]
        have hmp12Mat : cfg.Matches mp12 := by
          refine ⟨hmp12Len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hmp12_1 : mp12.getD 1 0#64 = nHypsBv := rfl
        have hmp12_3 : mp12.getD 3 0#64 = 0#64 := rfl
        have hmp12_10 : mp12.getD 10 0#64 = 4#64 := rfl
        have hbpCall' : work + (16 : BitVec 64) * (8 : BitVec 64) +
            cs[16 / 8]'(by omega) * ((1 : BitVec 64) +
              (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) + (2 : BitVec 64)) *
                ((cs[24 / 8]'(by omega) &&& (4294967295 : BitVec 64)) +
                  (2 : BitVec 64))) * (8 : BitVec 64) = bstackP := hbpCall
        clear hfwLe hbwLe hawLe hfstrLe hfwBv hbwBv hawBv htwBv hfpEq hbpEq hapEq htpEq
        rw [htpCall, hbpCall', hapCall, hfpCall]
        refine lia_check_bn_after_init hLoad hFarkas hCeil hDvdComb hDvdTight hBranch hUnsat
          (cfg := cfg) (nHypsBv := nHypsBv) (mp12 := mp12)
          (fs0 := (ws.drop 16).take fWords)
          (bs0 := (ws.drop (16 + fWords)).take bWords)
          (as0 := (ws.drop (16 + fWords + bWords)).take aWords)
          (ts0 := (ws.drop (16 + fWords + bWords + aWords)).take tWords)
          (R := array64 tailP tailL ⋆ R)
          hpw hps2 hpsLt hcw hcs4 hcsLt
          (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]; exact hmagic)
          (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]; exact hnvDiv)
          (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some])
          hnhMf hval hmp12Mat hmp12_1 hmp12_3 hmp12_10 hf0Len hb0Len ha0Len ht0Len
          (by framecalc)
          (fun ms' fs' bs' as' ts' m' hml' hfl' hbl' hal' htl' hm' =>
            hFail6 ms' fs' bs' as' ts' m' hml' (hfl'.trans hf0Len) (hbl'.trans hb0Len)
              (hal'.trans ha0Len) (htl'.trans ht0Len) (by framecalc))
          (fun ms' fs' bs' as' ts' m' hyps hml' hfl' hbl' hal' htl' hm' hParse hUns => by
            have ⟨ws', hwl', hmw'⟩ := hRejoin ms' fs' bs' as' ts' m' hml'
              (hfl'.trans hf0Len) (hbl'.trans hb0Len) (hal'.trans ha0Len)
              (htl'.trans ht0Len) (by framecalc)
            exact hQ 1#64 ws' m' (Or.inr rfl) hwl' hmw'
              (fun _ => ⟨nVarsBv.toNat, hyps, hParse, hUns⟩))

/-! ## 3. Top-Level Byte-Buffer Bridge: `lia_check_bytes_wp` -/

/-- WP soundness of `lia_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
public theorem lia_check_bytes_wp (Γ : Env)
    (hFast : Γ.Has "lia_check_fast" liaCheckWordsSpec)
    (hBn : Γ.Has "lia_check_bn" liaCheckWordsSpec) :
    ∀ xs m Q X, liaCheckBytesSpec xs m Q X → Func.wp Γ lia_check_bytes_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ m Q X
    ⟨pb, cb, R, hpl, hcl, hpbLt, hcbLt, hwlLt, hm, hQ⟩
  have hFail0 : ∀ m', (bytes prob pb ⋆ bytes cert cb ⋆ region work wlen.toNat ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hBytesCall : ∀ (fn : String), Γ.Has fn liaCheckWordsSpec →
      plen &&& (7 : BitVec 64) = 0#64 → clen &&& (7 : BitVec 64) = 0#64 →
      wp Γ Q X
        (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
          (Arg.var prob, Arg.var (plen >>> (OfNat.ofNat 3 : Nat)), Arg.var cert,
            Arg.var (clen >>> (OfNat.ofNat 3 : Nat)), Arg.var work,
            Arg.var (wlen >>> (OfNat.ofNat 3 : Nat)), ())
          fun r => Expr.ret (Arg.var r.fst, ())) m := by
    intro fn hFn hp7 hc7
    have hplMod : pb.length % 8 = 0 := by
      have h1 := congrArg BitVec.toNat hp7
      rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, hpl] at h1
      exact h1
    have hclMod : cb.length % 8 = 0 := by
      have h1 := congrArg BitVec.toNat hc7
      rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, hcl] at h1
      exact h1
    have hpwNat : (plen >>> (OfNat.ofNat 3 : Nat)).toNat = pb.length / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpl]
    have hcwNat : (clen >>> (OfNat.ofNat 3 : Nat)).toNat = cb.length / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hcl]
    have hwwNat : (wlen >>> (OfNat.ofNat 3 : Nat)).toNat = wlen.toNat / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    obtain ⟨ps, hpsLen, hpsB⟩ := exists_words64 (pb.length / 8) pb (by omega)
    obtain ⟨cs, hcsLen, hcsB⟩ := exists_words64 (cb.length / 8) cb (by omega)
    have hmw0 : (region work wlen.toNat ⋆ (bytes prob pb ⋆ bytes cert cb ⋆ R)) m := by framecalc
    obtain ⟨ws, wtail, hwsLen, hwtLen, hmw1⟩ :=
      region_to_array64_tail work wlen.toNat hwlLt hmw0
    have hmArr : (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆
        (bytes (work + BitVec.ofNat 64 (8 * (wlen.toNat / 8))) wtail ⋆ R)) m := by
      have h1 : (bytes prob (bytes64 ps) ⋆ bytes cert (bytes64 cs) ⋆
          array64 work ws ⋆ bytes (work + BitVec.ofNat 64 (8 * (wlen.toNat / 8))) wtail ⋆
          R) m := by rw [hpsB, hcsB]; framecalc
      rw [← array64_eq_bytes_lia prob ps (by omega),
        ← array64_eq_bytes_lia cert cs (by omega)] at h1
      clear hm hmw0 hmw1; framecalc
    have hBack : ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆
          (bytes (work + BitVec.ofNat 64 (8 * (wlen.toNat / 8))) wtail ⋆ R)) m' →
        (bytes prob pb ⋆ bytes cert cb ⋆ region work wlen.toNat ⋆ R) m' := by
      intro ws' m' hwl' hm'
      rw [array64_eq_bytes_lia prob ps (by omega), hpsB,
        array64_eq_bytes_lia cert cs (by omega), hcsB] at hm'
      have h1 := array64_tail_to_region work wlen.toNat hwlLt ws' wtail (by omega) hwtLen
        (by framecalc : ((array64 work ws' ⋆
          bytes (work + BitVec.ofNat 64 (8 * (wlen.toNat / 8))) wtail) ⋆
          (bytes prob pb ⋆ bytes cert cb ⋆ R)) m')
      clear hm'; framecalc
    apply wp_call_of_spec; apply hFn
    dsimp only [liaCheckWordsSpec, vals, Tup.map, Arg.val]
    refine ⟨ps, cs, ws, bytes (work + BitVec.ofNat 64 (8 * (wlen.toNat / 8))) wtail ⋆ R,
      by rw [hpwNat, hpsLen], by rw [hcwNat, hcsLen], by rw [hwwNat, hwsLen],
      by omega, by omega, by omega, hmArr, ?_⟩
    intro ret ws' m' hret hwl' hm' hok
    refine hQ ret m' hret (hBack ws' m' hwl' hm') (fun hr1 => ?_)
    have ⟨nVars, hyps, hParse, hUns⟩ := hok hr1
    exact ⟨ps, nVars, hyps, hpsB, hParse, hUns⟩
  unfold Func.wp lia_check_bytes_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 m hm
    · tactic => exact hFail0 m hm
    · tactic => exact hFail0 m hm
    · tactic => exact hFail0 m hm
    · tactic => exact hBytesCall "lia_check_fast" hFast (by assumption) (by assumption)
    · tactic => exact hBytesCall "lia_check_bn" hBn (by assumption) (by assumption)
    · tactic => exact hFail0 m hm

end LeanQbe.T.Examples.GrindCheckers.Cutsat
