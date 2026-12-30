/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2StripBase

/-!
# Core 2 Stripped IO-Op Match (`Ecdh4Bio.Core2Strip`)

Proves `core2_stripPureOps`: for every valid NIST P-256 ECDH input `inp`,
`stripPureOps (core2FullTrace inp) = chainIoOps (ecdh4Chain inp) 2`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem c2_strip_sg1Bwd0 (M : Ecdh4Model)
    (hbs0 : let bs := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
      bs.invZIn < 2 ^ 256 ∧ bs.invZ2 < 2 ^ 256)
    (hh2_5 : M.fwd6.h2s 5 < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA 2).val) ::
      stripPureOps (catT
        [[(0x003a#32, none, .pure), (0x003c#32, none, .pure)],
         c2SafeGcdTrace M.sg1 false,
         [(0x003e#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 14,
         [(0x0040#32, none, .pure), (0x0042#32, some (true, 0x0fc4#32, 4), .pure)],
         c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false]) =
      (blkSafeGcd1Bwd0.ops 2).map (·.toBioIoOp (mkTokVal (catF (pushSafeGcd M.sg1)
        (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false)))) ++
      [BioIoOp.evWait (1#32 <<< (evA 1).val)] := by
  let bs0 := ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0
  let tv := mkTokVal (catF (pushSafeGcd M.sg1) (pushBwd bs0 (M.fwd6.h2s 5) false))
  have hsg := stripPureOps_c2SafeGcd 2 M.sg1 false (pushBwd bs0 (M.fwd6.h2s 5) false 1)
    (pushBwd bs0 (M.fwd6.h2s 5) false 2) (pushBwd bs0 (M.fwd6.h2s 5) false 3) tv
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hm1 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 78) (th := 40) (tv := tv)
    hbs0.2 hbs0.1
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_3 M.sg1) (by omega)]
      simp only [pushBwd, fid3_val, Bool.false_eq_true, ↓reduceIte,
        show 78 + i - 78 = i by omega]
      exact getD_slice_head (by rw [m2h_len]; exact hi))
    (fun i hi => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_2 M.sg1) (by omega)]
      simp only [pushBwd, fid2_val, Bool.false_eq_true, ↓reduceIte,
        show 40 + i - 40 = i by omega]
      exact getD_slice_head (by rw [mul2H_len]; exact hi))
  have hm2 := map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 90) (th := 52) (tv := tv)
    hbs0.1 hh2_5
    (fun i _ => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_3 M.sg1) (by omega)]
      simp only [pushBwd, fid3_val, Bool.false_eq_true, ↓reduceIte,
        show 90 + i - 78 = 12 + i by omega]
      exact getD_slice_end (m2h_len _ _))
    (fun i _ => by
      simp only [tv, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_2 M.sg1) (by omega)]
      simp only [pushBwd, fid2_val, Bool.false_eq_true, ↓reduceIte,
        show 52 + i - 40 = 12 + i by omega]
      exact getD_slice_end (mul2H_len _ _))
  have hcat6 : ∀ (a1 a2 a3 a4 a5 a6 : List CoreStepSpec),
      stripPureOps (catT [a1, a2, a3, a4, a5, a6]) =
      stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++
      (stripPureOps a4 ++ (stripPureOps a5 ++ stripPureOps a6)))) := by
    intros; simp only [catT, stripPureOps_append]
  have hcatBwd : ∀ (a1 a2 a3 a4 a5 a6 : List CoreStepSpec),
      stripPureOps (catT [a1, a2, a3, a4, a5, a6]) =
      stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++
      (stripPureOps a4 ++ (stripPureOps a5 ++ stripPureOps a6)))) := hcat6
  have hmap4 : ∀ (a b c d : List BlockOp) (fn : BlockOp → BioIoOp),
      (a ++ b ++ c ++ d).map fn = a.map fn ++ b.map fn ++ c.map fn ++ d.map fn := by
    intros; simp only [List.map_append]
  have hbwd0 : stripPureOps (c2BwdIterTrace 0 bs0 (M.fwd6.h2s 5) false) =
      mul2HelperIoOps 3 2 (fe8OfNat bs0.invZ2) (fe8OfNat bs0.invZIn) ++
      (mul2HelperIoOps 3 2 (fe8OfNat bs0.invZIn) (fe8OfNat (M.fwd6.h2s 5)) ++
        [BioIoOp.evWait (1#32 <<< (evA 1).val)]) := by
    unfold c2BwdIterTrace
    have hcat7 : ∀ (a1 a2 a3 a4 a5 a6 a7 : List CoreStepSpec),
        stripPureOps (catT [a1, a2, a3, a4, a5, a6, a7]) =
        stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++ (stripPureOps a4 ++
        (stripPureOps a5 ++ (stripPureOps a6 ++ stripPureOps a7))))) := by
      intros; simp only [catT, stripPureOps_append]
    rw [hcat7, stripPureOps_m2h_nat]
    have h0b : bankSh 0 = 0 := rfl
    rw [h0b, strip_evAdv0]
    have hp1 : stripPureOps [(0x0044#32, none, .pure)] = [] := rfl
    have hp2 : stripPureOps [(0x0048#32, some (false, 0x0fc4#32, 4), .pure),
        (0x004a#32, none, .pure), (0x004c#32, none, .pure)] = [] := rfl
    have hp3 : stripPureOps [(0x0054#32, none, .pure)] = [] := rfl
    have hp4 : stripPureOps [(0x0056#32, some (false, 0x0fc4#32, 4), .pure),
        (0x0058#32, none, .pure), (0x005a#32, some (true, 0x0fc4#32, 4), .pure),
        (0x005c#32, none, .pure)] = [] := rfl
    have h2 : stripPureOps (if false = true then [] else
        [(0x0050#32, none, .pure)] ++
        mul2HelperTrace 0x09c0 3 2 c2Sp (limb32 bs0.invZIn 4) (limb32 bs0.invZIn 5)
          (limb32 bs0.invZIn 6) (limb32 bs0.invZIn 7) (w8OfNat (M.fwd6.h2s 5))) =
        mul2HelperIoOps 3 2 (fe8OfNat bs0.invZIn) (fe8OfNat (M.fwd6.h2s 5)) :=
      stripPureOps_m2h_nat bs0.invZIn (M.fwd6.h2s 5)
    rw [hp1, hp2, hp3, hp4, h2, List.nil_append, List.nil_append, List.nil_append, List.append_nil]
  rw [hcat6, strip_evAdv14, hbwd0, c2_ops_sg1Bwd0, hmap4, hm1, hm2]
  have hpA : stripPureOps [(0x003a#32, none, .pure), (0x003c#32, none, .pure)] = [] := rfl
  have hpB : stripPureOps [(0x003e#32, none, .pure)] = [] := rfl
  have hpC : stripPureOps [(0x0040#32, none, .pure),
      (0x0042#32, some (true, 0x0fc4#32, 4), .pure)] = [] := rfl
  rw [hpA, hpB, hpC, List.nil_append, List.nil_append, List.nil_append, ← List.cons_append, hsg]
  have hmapEv : ([BlockOp.evWait (evA 0)]).map (·.toBioIoOp tv) =
      [BioIoOp.evWait (1#32 <<< (evA 0).val)] := rfl
  change _ = _ ++ ([BlockOp.evWait (evA 0)]).map (·.toBioIoOp tv) ++ _ ++ _ ++ _
  rw [hmapEv]
  have hAssoc : ∀ {α : Type} (a b c d e : List α),
      a ++ (b ++ (c ++ (d ++ e))) = a ++ b ++ c ++ d ++ e := by
    intros; simp only [List.append_assoc]
  exact hAssoc _ _ _ _ _

private theorem pushDblPre_2 (acc : Ecdh4Acc) (scan : Bool) (mag sgn : Nat) (zq : Bool) (a0 : Nat) :
    pushDblPre acc scan mag sgn zq a0 2 =
      w8OfNat acc.x ++ mul2HWords (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2 := by
  unfold pushDblPre; generalize calcAPre acc.x acc.zsq = p; cases p; rfl

private theorem pushDblPre_3 (acc : Ecdh4Acc) (scan : Bool) (mag sgn : Nat) (zq : Bool) (a0 : Nat) :
    pushDblPre acc scan mag sgn zq a0 3 =
      m2hWords (calcAPre acc.x acc.zsq).1 (calcAPre acc.x acc.zsq).2 := by
  unfold pushDblPre; generalize calcAPre acc.x acc.zsq = p; cases p; rfl

private theorem pushWin64_2_len (k : Nat) : (pushWin64 k 2).length = 1 := rfl

private theorem pushWin64_3 (k : Nat) : pushWin64 k 3 = [] := rfl

private theorem pushStage8Eq_2_len (rz eq : Bool) : (pushStage8Eq rz eq 2).length = 1 := rfl

private theorem pushStage8Eq_3 (rz eq : Bool) : pushStage8Eq rz eq 3 = [] := rfl

private theorem map_tokMul2Helper_shift {m2h h2m : FifoId} {tm1 th1 tm2 th2 : Nat}
    {tv1 tv2 : FifoId → Nat → BitVec 32}
    (hm : ∀ i < 12, tv1 m2h (tm1 + i) = tv2 m2h (tm2 + i))
    (hh : ∀ i < 12, tv1 h2m (th1 + i) = tv2 h2m (th2 + i)) :
    (tokMul2Helper m2h h2m tm1 th1).map (·.toBioIoOp tv1) =
    (tokMul2Helper m2h h2m tm2 th2).map (·.toBioIoOp tv2) := by
  unfold tokMul2Helper
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp]
  have m0 := hm 0 (by decide)
  have m1 := hm 1 (by decide)
  have m2 := hm 2 (by decide)
  have m3 := hm 3 (by decide)
  have m4 := hm 4 (by decide)
  have m5 := hm 5 (by decide)
  have m6 := hm 6 (by decide)
  have m7 := hm 7 (by decide)
  have m8 := hm 8 (by decide)
  have m9 := hm 9 (by decide)
  have m10 := hm 10 (by decide)
  have m11 := hm 11 (by decide)
  have h0 := hh 0 (by decide)
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  have h3 := hh 3 (by decide)
  have h4 := hh 4 (by decide)
  have h5 := hh 5 (by decide)
  have h6 := hh 6 (by decide)
  have h7 := hh 7 (by decide)
  have h8 := hh 8 (by decide)
  have h9 := hh 9 (by decide)
  have h10 := hh 10 (by decide)
  have h11 := hh 11 (by decide)
  simp only [Nat.add_zero] at m0 h0
  rw [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem c2_pre_shift (ops1 ops2 : List BlockOp)
    (h1 : ops1 = [.evWait (evA 1), .evWait (evA 2)] ++ tokMul2Helper 3 2 0 9)
    (h2 : ops2 = [.evWait (evA 2)] ++ tokMul2Helper 3 2 0 8)
    (f1 f2 : FifoId → List (BitVec 32))
    (hf3 : f1 3 = []) (hf2 : (f1 2).length = 1) :
    ops1.map (·.toBioIoOp (mkTokVal (catF f1 f2))) =
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      ops2.map (·.toBioIoOp (mkTokVal f2)) := by
  subst h1 h2
  have hsh := map_tokMul2Helper_shift (m2h := 3) (h2m := 2) (tm1 := 0) (th1 := 9)
    (tm2 := 0) (th2 := 8)
    (tv1 := mkTokVal (catF f1 f2)) (tv2 := mkTokVal f2)
    (fun i _ => by simp only [mkTokVal, catF, hf3, List.nil_append])
    (fun i _ => by
      simp only [mkTokVal, catF]
      rw [getD_skip_l hf2 (by omega), show 9 + i - 1 = 8 + i by omega])
  have hmap2 : ∀ (a b : List BlockOp) (fn : BlockOp → BioIoOp),
      (a ++ b).map fn = a.map fn ++ b.map fn := by
    intros; simp only [List.map_append]
  rw [hmap2 [.evWait (evA 1), .evWait (evA 2)] (tokMul2Helper 3 2 0 9),
    hmap2 [.evWait (evA 2)] (tokMul2Helper 3 2 0 8), hsh]
  rfl

private theorem c2_win64_preEq (k : Nat) (acc : Ecdh4Acc) (mag sgn : Nat) (zq : Bool) (a0 : Nat) :
    (blkWin64DblPre.ops 2).map
      (·.toBioIoOp (mkTokVal (catF (pushWin64 k) (pushDblPre acc true mag sgn zq a0)))) =
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      ((blkDblPreScan 2).ops 2).map
        (·.toBioIoOp (mkTokVal (pushDblPre acc true mag sgn zq a0))) :=
  c2_pre_shift (blkWin64DblPre.ops 2) ((blkDblPreScan 2).ops 2)
    c2_ops_win64DblPre (c2_ops_dblPreScan 2)
    (pushWin64 k) (pushDblPre acc true mag sgn zq a0) (pushWin64_3 k) (pushWin64_2_len k)

private theorem c2_strip_win64_aux (k : Nat) (M : Ecdh4Model) (rem : Nat)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hrem : 63 - rem = 0) (hremZ : (rem == 0) = false) (hmod : rem % 3 = 0)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let d4_63 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m_63 := mkMadd d4_63.accOut d4_63.qx d4_63.qy d4_63.zeroQ
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      stripPureOps (catT
        [[(0x0060#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
         [(0x0062#32, none, .pure), (0x0066#32, some (true, 0x0fc4#32, 4), .pure)],
         c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2]) =
      (blkWin64DblPre.ops 2).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4_63.mag d4_63.sgn d4_63.zeroQ d4_63.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4_63 m_63) 2 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY rem 0) 2 ++
      [BioIoOp.evWait (1#32 <<< (evA 0).val)] := by
  intro d4_63 m_63
  have hwin64Lt : AccLt M.win64 :=
    hwin64Eq ▸ ecdh4MainAcc_lt k M.bwd7.tblX M.bwd7.tblY htX htY 0
  have hds := mkDbl4_step_bounds k 63 M.bwd7.tblX M.bwd7.tblY M.win64 hwin64Lt
  have hd4lt := mkDbl4_lt k 63 M.bwd7.tblX M.bwd7.tblY M.win64 htX htY
  have hm := mkMadd_c2_bounds d4_63.accOut d4_63.qx d4_63.qy d4_63.zeroQ hd4lt.2.2.2
  have hbody := stripPureOps_c2WinBody 2 M.win64 d4_63 m_63 hds.1 hds.2.1 hds.2.2.1 hds.2.2.2
    hm false
  have hrest := stripPureOps_c2WinRest k M.bwd7.tblX M.bwd7.tblY htX htY rem 0
  rw [c2_win64_preEq k M.win64 d4_63.mag d4_63.sgn d4_63.zeroQ d4_63.a0]
  have hnb2 : nextBank3 2 = 0 := rfl
  have htr : stripPureOps (catT
      [[(0x0060#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
       [(0x0062#32, none, .pure), (0x0066#32, some (true, 0x0fc4#32, 4), .pure)],
       c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2]) =
      (BioIoOp.evWait (1#32 <<< (evA 2).val) ::
        stripPureOps (c2WinTrace 2 M.win64 d4_63 m_63 false)) ++
      stripPureOps (c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem 0) := by
    have hlp : c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY (rem + 1) 2 =
        c2WinTrace 2 M.win64 d4_63 m_63 false ++
        c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem 0 := by
      rw [c2WinLoopTrace_succ k M.bwd7.tblX M.bwd7.tblY rem 2]
      dsimp only
      rw [hrem, show 63 - 0 = 63 from rfl, hremZ, hnb2, ← hwin64Eq]
    have hcat4 : ∀ (a1 a2 a3 a4 : List CoreStepSpec),
        stripPureOps (catT [a1, a2, a3, a4]) =
        stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++ stripPureOps a4)) := by
      intros; simp only [catT, stripPureOps_append]
    rw [hcat4, strip_evAdv7, hlp, stripPureOps_append]
    have hp1 : stripPureOps [(0x0060#32, none, .pure)] = [] := rfl
    have hp2 : stripPureOps [(0x0062#32, none, .pure),
        (0x0066#32, some (true, 0x0fc4#32, 4), .pure)] = [] := rfl
    rw [hp1, hp2, List.nil_append, List.nil_append, List.singleton_append, List.cons_append]
  rw [hnb2] at hbody
  have hmodFin : (⟨((0 : Fin 3).val + rem) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := by
    ext; simpa using hmod
  rw [hmodFin] at hrest
  have hstep : ∀ {α : Type} (x y z : α) (a b c d : List α),
      (y :: d = c ++ [z]) →
      x :: ((a ++ b ++ [y]) ++ d) = (x :: a) ++ b ++ c ++ [z] := by
    intro α x y z a b c d h
    rw [List.append_assoc, List.append_assoc, List.singleton_append, h]
    simp only [List.cons_append, List.append_assoc]
  rw [htr, hbody]
  exact hstep (BioIoOp.evWait (1#32 <<< (evA 1).val)) (BioIoOp.evWait (1#32 <<< (evA 0).val))
    (BioIoOp.evWait (1#32 <<< (evA 0).val))
    (((blkDblPreScan 2).ops 2).map
      (·.toBioIoOp (mkTokVal (pushDblPre M.win64 true d4_63.mag d4_63.sgn d4_63.zeroQ d4_63.a0))))
    (chainIoOps (ecdh4WinBodyEntries 0 d4_63 m_63) 2)
    (chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY rem 0) 2)
    (stripPureOps (c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY rem 0))
    hrest

private theorem c2_strip_win64 (k : Nat) (M : Ecdh4Model)
    (htX : ∀ i, M.bwd7.tblX i < 2 ^ 256) (htY : ∀ i < 8, M.bwd7.tblY i < p256)
    (hwin64Eq : M.win64 = ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY 0) :
    let d4_63 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m_63 := mkMadd d4_63.accOut d4_63.qx d4_63.qy d4_63.zeroQ
    BioIoOp.evWait (1#32 <<< (evA 1).val) ::
      stripPureOps (catT
        [[(0x0060#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
         [(0x0062#32, none, .pure), (0x0066#32, some (true, 0x0fc4#32, 4), .pure)],
         c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2]) =
      (blkWin64DblPre.ops 2).map (·.toBioIoOp (mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4_63.mag d4_63.sgn d4_63.zeroQ d4_63.a0)))) ++
      chainIoOps (ecdh4WinBodyEntries 0 d4_63 m_63) 2 ++
      chainIoOps (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY 63 0) 2 ++
      [BioIoOp.evWait (1#32 <<< (evA 0).val)] :=
  c2_strip_win64_aux k M 63 htX htY rfl rfl rfl hwin64Eq

private theorem map_tokMul2Helper_cat_pre (f1 f2 : FifoId → List (BitVec 32))
    (x pA pT : Nat) (hpA : pA < 2 ^ 256) (hpT : pT < 2 ^ 256)
    (hf1_3 : f1 3 = []) (hf1_2 : (f1 2).length = 1)
    (hf2_3 : f2 3 = m2hWords pA pT) (hf2_2 : f2 2 = w8OfNat x ++ mul2HWords pA pT) :
    (tokMul2Helper 3 2 0 9).map (·.toBioIoOp (mkTokVal (catF f1 f2))) =
      mul2HelperIoOps 3 2 (fe8OfNat pA) (fe8OfNat pT) :=
  map_tokMul2Helper_eq (m2h := 3) (h2m := 2) (tm := 0) (th := 9)
    (tv := mkTokVal (catF f1 f2)) hpA hpT
    (fun i _ => by simp only [mkTokVal, catF, hf1_3, hf2_3, List.nil_append, Nat.zero_add])
    (fun i _ => by
      simp only [mkTokVal, catF, hf2_2]
      rw [getD_skip_l hf1_2 (by omega), getD_skip_l (w8_len x) (by omega),
        show 9 + i - 1 - 8 = i by omega])

private theorem c2_strip_tail (M : Ecdh4Model)
    (hdbl1Y : M.dbl1Step.yIn < 2 ^ 256 ∧ M.dbl1Step.zIn < 2 ^ 256 ∧
      M.dbl1Step.aPreA < 2 ^ 256 ∧ M.dbl1Step.aPreT < 2 ^ 256) :
    BioIoOp.evWait (1#32 <<< (evA 0).val) ::
      stripPureOps (catT
        [[(0x0078#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
         [(0x007a#32, none, .pure), (0x007c#32, none, .pure)],
         c2DblNTrace 1 (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
           (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2 [M.dbl1Step],
         [(0x007e#32, none, .pure), (0x0080#32, none, .pure)],
         c2SafeGcdTrace M.sg2 true,
         [(0x0082#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
         [(0x0084#32, none, .pure), (0x0086#32, none, .pure)],
         evWaitTrace 0x0200 c2ShAddr (4#32 <<< 7),
         [(0x0088#32, none, .pure), (0x008a#32, none, .pure)],
         pop8Trace 0x01d8 2 c2P0 (w8OfNat M.sharedRaw),
         [(0x008c#32, none, .pure), (0x008e#32, none, .pure), (0x0090#32, none, .pure)],
         feFreezeTrace 0x02e0#32 0x0228#32 c2P0 c2P0 0x0092#32,
         [(0x0092#32, none, .pure), (0x0094#32, none, .pure)],
         push8Trace 0x01c4 2 c2P0 (w8OfNat M.sharedOut),
         [(0x0096#32, none, .fifoPush 1 0#32)]]) =
      chainIoOps
        [(blkStage8EqDblPre,
            mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
              (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
         (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
         (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))] 2 := by
  have hcp8 := calcAPre_lt M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq
  have hm8 := map_tokMul2Helper_cat_pre (pushStage8Eq M.rZero M.eqFlag)
    (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0)
    M.win0Dbl4.accOut.x (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
    (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2 hcp8.1 hcp8.2
    (pushStage8Eq_3 M.rZero M.eqFlag) (pushStage8Eq_2_len M.rZero M.eqFlag)
    (pushDblPre_3 M.win0Dbl4.accOut false 0 0 false M.dbl1A0)
    (pushDblPre_2 M.win0Dbl4.accOut false 0 0 false M.dbl1A0)
  have hd1 := stripPureOps_c2DblIter 2 M.dbl1Step true hdbl1Y.1 hdbl1Y.2.1
    hdbl1Y.2.2.1 hdbl1Y.2.2.2
  let tv10 := mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M))
  have hsg2 := stripPureOps_c2SafeGcd 0 M.sg2 true (pushStage10 M 1) (pushStage10 M 2)
    (pushStage10 M 3) tv10 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hpop10 := map_tokPop8_eq (f := 2) (t := 40) (tv := tv10) (w8_len M.sharedRaw)
    fun i hi => by
      simp only [tv10, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_2 M.sg2) (by omega)]
      simp only [pushStage10, fid2_val, show 40 + i - 40 = i by omega]
      exact getD_slice_head (by rw [w8_len]; exact hi)
  have hpush10 := map_tokPush8_eq (f := 2) (t := 48) (tv := tv10) (w8_len M.sharedOut)
    fun i _ => by
      simp only [tv10, mkTokVal, catF]
      rw [getD_skip_l (pushSafeGcd_len_2 M.sg2) (by omega)]
      simp only [pushStage10, fid2_val, show 48 + i - 40 = 8 + i by omega]
      exact getD_slice_end (w8_len _)
  have hack10 : mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)) 1 28 = 0#32 := by
    simp only [mkTokVal, catF]
    rw [getD_skip_l (pushSafeGcd_len_1 M.sg2) (by omega)]
    simp only [pushStage10, fid1_val, List.append_assoc]
    rw [getD_skip_l (w8_len _) (by omega), getD_skip_l (mul2H_len _ _) (by omega)]
    simp only [show 28 - 8 - 8 - 12 = 0 by omega, List.getD_cons_zero]
  have hnb1 : nextBank3 1 = 2 := rfl
  have hnb2 : nextBank3 2 = 0 := rfl
  have hdbl1Tr : stripPureOps (c2DblNTrace 1
      (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
      (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2 [M.dbl1Step]) =
      mul2HelperIoOps 3 2
        (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1)
        (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) ++
      (BioIoOp.evWait (1#32 <<< (evA 2).val) ::
        stripPureOps (c2DblIterTrace 2 M.dbl1Step true)) := by
    unfold c2DblNTrace c2DblLoopTrace
    have hcat6 : ∀ (a1 a2 a3 a4 a5 a6 : List CoreStepSpec),
        stripPureOps (catT [a1, a2, a3, a4, a5, a6]) =
        stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++
          (stripPureOps a4 ++ (stripPureOps a5 ++ stripPureOps a6)))) := by
      intros; simp only [catT, stripPureOps_append]
    rw [hcat6, stripPureOps_m2h_nat, show bankSh 1 = 7 from rfl, strip_evAdv7, hnb1]
    have hp1 : stripPureOps [(0x009c#32, some (true, 0x0fcc#32, 4), .pure),
        (0x009e#32, some (true, 0x0fc8#32, 4), .pure),
        (0x00a0#32, none, .pure)] = [] := rfl
    have hp2 : stripPureOps [(0x00a4#32, none, .pure)] = [] := rfl
    have hp3 : stripPureOps [(0x00d4#32, some (false, 0x0fcc#32, 4), .pure),
        (0x00d6#32, none, .pure)] = [] := rfl
    rw [hp1, hp2, hp3]
    simp only [List.nil_append, List.append_nil, List.cons_append]
  simp only [chainIoOps_cons, chainIoOps_nil, List.append_nil]
  rw [c2_ops_stage8EqDblPre, c2_ops_sg2Stage10]
  generalize hLd1 : ((blkDblIterLast 2).ops 2).map
    (·.toBioIoOp (mkTokVal (pushDblIter M.dbl1Step true))) = Ld1
  generalize hsg0def : tokC2SafeGcd 0 = sgOps0
  generalize htd1 : c2DblIterTrace 2 M.dbl1Step true = td1
  generalize htsg2 : c2SafeGcdTrace M.sg2 true = tsg2
  have hmap2 : ∀ (a b : List BlockOp) (fn : BlockOp → BioIoOp),
      (a ++ b).map fn = a.map fn ++ b.map fn := by
    intros; simp only [List.map_append]
  have hmap5 : ∀ (a b c d e : List BlockOp) (fn : BlockOp → BioIoOp),
      (a ++ b ++ c ++ d ++ e).map fn =
      a.map fn ++ b.map fn ++ c.map fn ++ d.map fn ++ e.map fn := by
    intros; simp only [List.map_append]
  rw [hmap2 [.evWait (evA 0), .evWait (evA 1)] (tokMul2Helper 3 2 0 9),
    hmap5 sgOps0 [.evWait (evA 1), .evWait (evB 1)] (tokPop8 2 40) (tokPush8 2 48)
      [.push 1 28 false],
    hm8, hpop10, hpush10]
  simp only [↓reduceIte, hnb2] at hd1
  rw [hLd1, htd1] at hd1
  rw [hsg0def, htsg2] at hsg2
  rw [htd1] at hdbl1Tr
  have hcat17 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : List CoreStepSpec),
      stripPureOps (catT
        [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]) =
      stripPureOps a1 ++ (stripPureOps a2 ++ (stripPureOps a3 ++ (stripPureOps a4 ++
      (stripPureOps a5 ++ (stripPureOps a6 ++ (stripPureOps a7 ++ (stripPureOps a8 ++
      (stripPureOps a9 ++ (stripPureOps a10 ++ (stripPureOps a11 ++ (stripPureOps a12 ++
      (stripPureOps a13 ++ (stripPureOps a14 ++ (stripPureOps a15 ++
      (stripPureOps a16 ++ stripPureOps a17))))))))))))))) := by
    intros; simp only [catT, stripPureOps_append]
  rw [hcat17, hdbl1Tr, strip_evAdv0, stripPureOps_evWait,
    stripPureOps_pop8 _ _ _ _ (w8_len _), stripPureOps_feFreeze,
    stripPureOps_push8 _ _ _ _ (w8_len _)]
  generalize mul2HelperIoOps 3 2
    (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1)
    (fe8OfNat (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) = M8
  simp only [stripPureOps_nil, stripPureOps_cons_pure, stripPureOps_cons_push,
    List.nil_append, List.cons_append, List.append_assoc]
  have hseg : BioIoOp.evWait (1#32 <<< (evA 2).val) ::
      (stripPureOps td1 ++ stripPureOps tsg2) =
      Ld1 ++ sgOps0.map (·.toBioIoOp tv10) :=
    strip_chain_cons hd1 hsg2
  have hseg' : ∀ rest,
      BioIoOp.evWait (1#32 <<< (evA 2).val) ::
        (stripPureOps td1 ++ (stripPureOps tsg2 ++ rest)) =
      Ld1 ++ (sgOps0.map (·.toBioIoOp tv10) ++ rest) := fun rest => by
    rw [← List.append_assoc, ← List.cons_append, hseg, List.append_assoc]
  rw [hseg']
  have heB1 : (4#32 : BitVec 32) <<< 7 = 1#32 <<< (evB 1).val := by decide
  rw [heB1]
  generalize sgOps0.map (·.toBioIoOp tv10) = Lsg0
  simp only [List.map_cons, List.map_nil, BlockOp.toBioIoOp, List.nil_append, List.cons_append]
  rw [hack10]

private theorem catT_split_c2
    (x1 x2 x3 x4 x5 x6 x7 x8 z1 z2 z3 z4 z5
     y1 y2 y3 y4 y5 y6 b1 b2 b3 b4 b5 b6
     w1 w2 w3 w4
     t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 : List CoreStepSpec) :
    catT [x1, x2, x3, x4, x5, x6, x7, x8, z1, z2, z3, z4, z5,
          y1, y2, y3, y4, y5, y6, b1, b2, b3, b4, b5, b6,
          w1, w2, w3, w4,
          t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17] =
    catT [x1, x2, x3, x4, x5, x6, x7, x8] ++ (z1 ++ (z2 ++ (z3 ++ (z4 ++ (z5 ++
    (catT [y1, y2, y3, y4, y5, y6] ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++
    (catT [w1, w2, w3, w4] ++
      catT [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16,
        t17]))))))))))))) := by
  simp only [catT, List.append_assoc]

private theorem c2_htrace_split (k py : Nat) (M : Ecdh4Model) :
    stripPureOps (core2FullTraceOf k py M) =
      stripPureOps (catT
        [[(0x0000#32, none, .pure), (0x0004#32, none, .pure),
          (0x0006#32, some (true, 0x0fc0#32, 4), .pure),
          (0x0008#32, none, .pure), (0x000a#32, none, .pure),
          (0x000c#32, none, .evWait 1#32), (0x000e#32, none, .pure)],
         mul2HelperTrace 0x09c0 3 2 c2Sp
           (limb32 py 4) (limb32 py 5) (limb32 py 6) (limb32 py 7) (w8OfNat ecdh4R2),
         [(0x0012#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
         [(0x0014#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
         [(0x0016#32, none, .pure), (0x0018#32, some (true, 0x0fc4#32, 4), .pure)],
         c2ZadduIterTrace 2 (zadduStepAt M.st1 M.st2 0)]) ++
      (stripPureOps (c2ZadduIterTrace 0 (zadduStepAt M.st1 M.st2 1)) ++
      (stripPureOps (c2ZadduIterTrace 1 (zadduStepAt M.st1 M.st2 2)) ++
      (stripPureOps (c2ZadduIterTrace 2 (zadduStepAt M.st1 M.st2 3)) ++
      (stripPureOps (c2ZadduIterTrace 0 (zadduStepAt M.st1 M.st2 4)) ++
      (stripPureOps (c2ZadduIterTrace 1 (zadduStepAt M.st1 M.st2 5)) ++
      (stripPureOps (catT
        [[(0x003a#32, none, .pure), (0x003c#32, none, .pure)],
         c2SafeGcdTrace M.sg1 false,
         [(0x003e#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 14,
         [(0x0040#32, none, .pure), (0x0042#32, some (true, 0x0fc4#32, 4), .pure)],
         c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false]) ++
      (stripPureOps (c2BwdIterTrace 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false) ++
      (stripPureOps (c2BwdIterTrace 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false) ++
      (stripPureOps (c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false) ++
      (stripPureOps (c2BwdIterTrace 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false) ++
      (stripPureOps (c2BwdIterTrace 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false) ++
      (stripPureOps (c2BwdIterTrace 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true) ++
      (stripPureOps (catT
        [[(0x0060#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 7,
         [(0x0062#32, none, .pure), (0x0066#32, some (true, 0x0fc4#32, 4), .pure)],
         c2WinLoopTrace k M.bwd7.tblX M.bwd7.tblY 64 2]) ++
       stripPureOps (catT
        [[(0x0078#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
         [(0x007a#32, none, .pure), (0x007c#32, none, .pure)],
         c2DblNTrace 1 (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
           (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2 [M.dbl1Step],
         [(0x007e#32, none, .pure), (0x0080#32, none, .pure)],
         c2SafeGcdTrace M.sg2 true,
         [(0x0082#32, none, .pure)], evAdvWaitATrace 0x020c c2ShAddr 0,
         [(0x0084#32, none, .pure), (0x0086#32, none, .pure)],
         evWaitTrace 0x0200 c2ShAddr (4#32 <<< 7),
         [(0x0088#32, none, .pure), (0x008a#32, none, .pure)],
         pop8Trace 0x01d8 2 c2P0 (w8OfNat M.sharedRaw),
         [(0x008c#32, none, .pure), (0x008e#32, none, .pure), (0x0090#32, none, .pure)],
         feFreezeTrace 0x02e0#32 0x0228#32 c2P0 c2P0 0x0092#32,
         [(0x0092#32, none, .pure), (0x0094#32, none, .pure)],
         push8Trace 0x01c4 2 c2P0 (w8OfNat M.sharedOut),
         [(0x0096#32, none, .fifoPush 1 0#32)]])))))))))))))) := by
  unfold core2FullTraceOf
  have hsplit : ∀ (a b c d e f g h i j k l m n o : List CoreStepSpec),
      stripPureOps (a ++
        (b ++ (c ++ (d ++
          (e ++ (f ++ (g ++ (h ++ (i ++ (j ++ (k ++ (l ++ (m ++ (n ++ o)))))))))))))) =
      stripPureOps a ++ (stripPureOps b ++ (stripPureOps c ++ (stripPureOps d ++
      (stripPureOps e ++ (stripPureOps f ++ (stripPureOps g ++ (stripPureOps h ++
      (stripPureOps i ++ (stripPureOps j ++ (stripPureOps k ++ (stripPureOps l ++
      (stripPureOps m ++ (stripPureOps n ++ stripPureOps o))))))))))))) := by
    intros
    simp only [stripPureOps_append]
  rw [← hsplit]
  apply congrArg stripPureOps
  generalize calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq = p8
  cases p8 with
  | mk s8A s8T =>
    exact catT_split_c2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem ecdh4ChainOf_eq (inp : P256Ecdh4Input) (M : Ecdh4Model) :
    let k := ecdh4WordsVal inp.1
    let px := ecdh4WordsVal inp.2.1
    let py := ecdh4WordsVal inp.2.2
    let initHost : FifoId → List (BitVec 32) := fun f =>
      match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []
    let d4_63 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
    let m_63 := mkMadd d4_63.accOut d4_63.qx d4_63.qy d4_63.zeroQ
    ecdh4ChainOf inp M =
      (blkStage12Z0,
        mkTokVal (catF initHost (catF (catF (pushStage1 px py M.st1) (pushStage2 M.st1 M.st2))
          (pushZaddu (zadduStepAt M.st1 M.st2 0))))) ::
        ([(blkZaddu 0, mkTokVal (pushZaddu (zadduStepAt M.st1 M.st2 1))),
          (blkZaddu 1, mkTokVal (pushZaddu (zadduStepAt M.st1 M.st2 2))),
          (blkZaddu 2, mkTokVal (pushZaddu (zadduStepAt M.st1 M.st2 3))),
          (blkZaddu 0, mkTokVal (pushZaddu (zadduStepAt M.st1 M.st2 4))),
          (blkZaddu 1, mkTokVal (pushZaddu (zadduStepAt M.st1 M.st2 5)))] ++
        (blkSafeGcd1Bwd0,
          mkTokVal (catF (pushSafeGcd M.sg1)
            (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false))) ::
        ([(blkBwdMid 1,
          mkTokVal (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4) false)),
          (blkBwdMid 2,
            mkTokVal (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3) false)),
          (blkBwdMid 0,
            mkTokVal (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2) false)),
          (blkBwdMid 1,
            mkTokVal (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1) false)),
          (blkBwdMid 2,
            mkTokVal (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0) false)),
          (blkBwdLast,  mkTokVal (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6) 0 true))] ++
        (blkWin64DblPre,
          mkTokVal (catF (pushWin64 k)
            (pushDblPre M.win64 true d4_63.mag d4_63.sgn d4_63.zeroQ d4_63.a0))) ::
        (ecdh4WinBodyEntries 0 d4_63 m_63 ++
        (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY 63 0 ++
        [(blkStage8EqDblPre,
            mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
              (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
         (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
         (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))])))) := rfl

theorem chainIoOps_ecdh4_shape (cid : CoreId)
    (e1 z1 z2 z3 z4 z5 sg1 b1 b2 b3 b4 b5 b6 w64 t1 t2 t3 : ChainEntry)
    (body rest : List ChainEntry) :
    chainIoOps (e1 :: ([z1, z2, z3, z4, z5] ++ sg1 :: ([b1, b2, b3, b4, b5, b6] ++
      w64 :: (body ++ (rest ++ [t1, t2, t3]))))) cid =
    (e1.1.ops cid).map (·.toBioIoOp e1.2) ++
    ((z1.1.ops cid).map (·.toBioIoOp z1.2) ++
    ((z2.1.ops cid).map (·.toBioIoOp z2.2) ++
    ((z3.1.ops cid).map (·.toBioIoOp z3.2) ++
    ((z4.1.ops cid).map (·.toBioIoOp z4.2) ++
    ((z5.1.ops cid).map (·.toBioIoOp z5.2) ++
    ((sg1.1.ops cid).map (·.toBioIoOp sg1.2) ++
    ((b1.1.ops cid).map (·.toBioIoOp b1.2) ++
    ((b2.1.ops cid).map (·.toBioIoOp b2.2) ++
    ((b3.1.ops cid).map (·.toBioIoOp b3.2) ++
    ((b4.1.ops cid).map (·.toBioIoOp b4.2) ++
    ((b5.1.ops cid).map (·.toBioIoOp b5.2) ++
    ((b6.1.ops cid).map (·.toBioIoOp b6.2) ++
    (((w64.1.ops cid).map (·.toBioIoOp w64.2) ++ chainIoOps body cid ++ chainIoOps rest cid) ++
     chainIoOps [t1, t2, t3] cid))))))))))))) := by
  simp only [chainIoOps_cons, chainIoOps_append, chainIoOps_nil, List.append_nil, List.append_assoc]

private theorem core2_stripPureOps_of (inp : P256Ecdh4Input) (M : Ecdh4Model)
    (hpyL : inp.2.2.length = 8) (hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256)
    (hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256)
    (hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256)
    (hfwd6Eq : M.fwd6 = ecdh4FwdRun M.st1 M.st2 6)
    (hinv8Lt : M.sg1.dOut < 2 ^ 256)
    (hbwd7Eq : M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7)
    (htY0 : M.st1.tblY0 < p256)
    (hwin64Eq : M.win64 = ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY 0)
    (hdbl1Y : M.dbl1Step.yIn < 2 ^ 256 ∧ M.dbl1Step.zIn < 2 ^ 256 ∧
      M.dbl1Step.aPreA < 2 ^ 256 ∧ M.dbl1Step.aPreT < 2 ^ 256) :
    stripPureOps (core2FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2) M) =
      chainIoOps (ecdh4ChainOf inp M) 2 := by
  have hfwd := fun d => ecdh4FwdRun_lt M.st1 M.st2 hs1Lt hs2Lt d
  have hzLt : ∀ d, let zs := zadduStepAt M.st1 M.st2 d
      zs.zIn < 2 ^ 256 ∧ zs.h2 < 2 ^ 256 ∧ zs.aIn < 2 ^ 256 ∧
      zs.cVal < 2 ^ 256 ∧ zs.qyIn < 2 ^ 256 ∧ zs.dVal < 2 ^ 256 := fun d => by
    have hf := hfwd d
    have h := mkZadduStep_lt _ _ _ _ _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1⟩
  have hfwd6 := hfwd6Eq ▸ hfwd 6
  have hbwdAt := fun d => ecdh4BwdStepAt_lt M.fwd6 M.sg1.dOut d hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1 7
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := by
      intro d; induction d with | zero => rfl | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6]; exact htY0
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  have hblk1 := c2_strip_blk1 inp M hpyL hpyLt (hzLt 0)
  dsimp only at hblk1
  have hsg1Bwd0 := c2_strip_sg1Bwd0 M ⟨(hbwdAt 0).1, (hbwdAt 0).2.1⟩ (hfwd6.2.2.2.2.2.2.2 5)
  have hwin64 := c2_strip_win64 (ecdh4WordsVal inp.1) M hbwd7Lt.2.1 htY hwin64Eq
  dsimp only at hwin64
  have htail := c2_strip_tail M hdbl1Y
  have hz1 := stripPureOps_c2Zaddu 0 (zadduStepAt M.st1 M.st2 1)
    (hzLt 1).1 (hzLt 1).2.1 (hzLt 1).2.2.1 (hzLt 1).2.2.2.1 (hzLt 1).2.2.2.2.1 (hzLt 1).2.2.2.2.2
  have hz2 := stripPureOps_c2Zaddu 1 (zadduStepAt M.st1 M.st2 2)
    (hzLt 2).1 (hzLt 2).2.1 (hzLt 2).2.2.1 (hzLt 2).2.2.2.1 (hzLt 2).2.2.2.2.1 (hzLt 2).2.2.2.2.2
  have hz3 := stripPureOps_c2Zaddu 2 (zadduStepAt M.st1 M.st2 3)
    (hzLt 3).1 (hzLt 3).2.1 (hzLt 3).2.2.1 (hzLt 3).2.2.2.1 (hzLt 3).2.2.2.2.1 (hzLt 3).2.2.2.2.2
  have hz4 := stripPureOps_c2Zaddu 0 (zadduStepAt M.st1 M.st2 4)
    (hzLt 4).1 (hzLt 4).2.1 (hzLt 4).2.2.1 (hzLt 4).2.2.2.1 (hzLt 4).2.2.2.2.1 (hzLt 4).2.2.2.2.2
  have hz5 := stripPureOps_c2Zaddu 1 (zadduStepAt M.st1 M.st2 5)
    (hzLt 5).1 (hzLt 5).2.1 (hzLt 5).2.2.1 (hzLt 5).2.2.2.1 (hzLt 5).2.2.2.2.1 (hzLt 5).2.2.2.2.2
  have hb1 := stripPureOps_c2BwdMid 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 1) (M.fwd6.h2s 4)
    (hbwdAt 1).2.1 (hbwdAt 1).1 (hfwd6.2.2.2.2.2.2.2 4)
  have hb2 := stripPureOps_c2BwdMid 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 2) (M.fwd6.h2s 3)
    (hbwdAt 2).2.1 (hbwdAt 2).1 (hfwd6.2.2.2.2.2.2.2 3)
  have hb3 := stripPureOps_c2BwdMid 0 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 3) (M.fwd6.h2s 2)
    (hbwdAt 3).2.1 (hbwdAt 3).1 (hfwd6.2.2.2.2.2.2.2 2)
  have hb4 := stripPureOps_c2BwdMid 1 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 4) (M.fwd6.h2s 1)
    (hbwdAt 4).2.1 (hbwdAt 4).1 (hfwd6.2.2.2.2.2.2.2 1)
  have hb5 := stripPureOps_c2BwdMid 2 (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 5) (M.fwd6.h2s 0)
    (hbwdAt 5).2.1 (hbwdAt 5).1 (hfwd6.2.2.2.2.2.2.2 0)
  have hb6 := stripPureOps_c2BwdLast (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 6)
    (hbwdAt 6).2.1 (hbwdAt 6).1
  have hall := strip_chain_start hblk1 (strip_chain_cons hz1 (strip_chain_cons hz2
    (strip_chain_cons hz3 (strip_chain_cons hz4 (strip_chain_cons hz5
    (strip_chain_cons hsg1Bwd0 (strip_chain_cons hb1 (strip_chain_cons hb2
    (strip_chain_cons hb3 (strip_chain_cons hb4 (strip_chain_cons hb5
    (strip_chain_cons hb6 (strip_chain_cons hwin64 htail)))))))))))))
  rw [c2_htrace_split (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2) M, hall]
  have hch := ecdh4ChainOf_eq inp M
  dsimp only at hch
  rw [hch, chainIoOps_ecdh4_shape]
  refine congrArg (· ++ _) (congrArg (fun g => (blkStage12Z0.ops 2).map (·.toBioIoOp (mkTokVal g)))
    (funext fun f => ?_))
  rcases f with ⟨n, hn⟩
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem mkEcdh4ModelAux_elim (dMain k px py : Nat) (P : Ecdh4Model → Prop)
    (h : ∀ (M : Ecdh4Model),
      M.st1 = mkStage1 px py →
      M.st2 = mkStage2 M.st1 →
      M.fwd6 = ecdh4FwdRun M.st1 M.st2 6 →
      M.sg1 = mkSgRun M.fwd6.zCur constE0Mont →
      M.bwd7 = ecdh4BwdRun M.fwd6 M.sg1.dOut 7 →
      M.win64 = mkWin64Acc k M.bwd7.tblX M.bwd7.tblY →
      M.win0Dbl4 = mkDbl4 k 0 M.bwd7.tblX M.bwd7.tblY
        (ecdh4MainAcc k M.bwd7.tblX M.bwd7.tblY dMain) →
      M.dbl1Step = mkDblStep M.win0Dbl4.accOut
        (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
                  (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2) false →
      P M) :
    P (mkEcdh4ModelAux dMain k px py) := by
  unfold mkEcdh4ModelAux
  exact h _ rfl rfl rfl rfl rfl rfl rfl rfl

private theorem mkEcdh4ModelAux_c2_strip (dMain : Nat) (inp : P256Ecdh4Input)
    (hV : P256Ecdh4ValidInput inp) :
    stripPureOps (core2FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2)
      (mkEcdh4ModelAux dMain (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
        (ecdh4WordsVal inp.2.2))) =
    chainIoOps (ecdh4ChainOf inp
      (mkEcdh4ModelAux dMain (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
        (ecdh4WordsVal inp.2.2))) 2 := by
  apply mkEcdh4ModelAux_elim dMain (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2)
    (fun M => stripPureOps (core2FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2) M) =
      chainIoOps (ecdh4ChainOf inp M) 2)
  intro M hs1Eq hs2Eq hfwd6Eq hsg1Eq hbwd7Eq hw64Eq hw0Eq hd1Eq
  have hpyLt : ecdh4WordsVal inp.2.2 < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.2
    rwa [hV.2.2.1] at this
  have hs1Lt : M.st1.pxM < 2 ^ 256 ∧ M.st1.pyM < 2 ^ 256 ∧
      M.st1.y2M < 2 ^ 256 ∧ M.st1.tblY0 < 2 ^ 256 := by
    rw [hs1Eq]
    exact ⟨ecdh4Mul_lt _ _, ecdh4Mul_lt _ _, ecdh4Add_lt _ _, ecdh4Freeze_lt_pow _⟩
  have hs2Lt : M.st2.x1p < 2 ^ 256 ∧ M.st2.y1p < 2 ^ 256 ∧
      M.st2.x2Out < 2 ^ 256 ∧ M.st2.y2p < 2 ^ 256 := by
    rw [hs2Eq]
    exact ⟨ecdh4Mul_lt _ _, ecdh4Sqr_lt _, ecdh4Sub_lt _ _, ecdh4Sub_lt _ _⟩
  have hfwd6 := hfwd6Eq ▸ ecdh4FwdRun_lt M.st1 M.st2 hs1Lt hs2Lt 6
  have hinv8Lt : M.sg1.dOut < 2 ^ 256 := by rw [hsg1Eq]; exact mkSgRun_dOut_lt _ _
  have hbwd7Lt := hbwd7Eq ▸ ecdh4BwdRun_lt M.fwd6 M.sg1.dOut hinv8Lt hfwd6.2.2.2.2.2.1
    hfwd6.2.2.2.2.2.2.1 7
  have htY0 : M.st1.tblY0 < p256 := by rw [hs1Eq]; exact ecdh4Freeze_lt _
  have hfwdTblY0 : M.fwd6.tblY 0 < p256 := by
    have hkeep : ∀ d, (ecdh4FwdRun M.st1 M.st2 d).tblY 0 = M.st1.tblY0 := by
      intro d
      induction d with
      | zero => rfl
      | succ _ ih => exact ih
    rw [hfwd6Eq, hkeep 6]
    exact htY0
  have htY : ∀ i < 8, M.bwd7.tblY i < p256 := fun i hi =>
    hbwd7Eq ▸ ecdh4BwdRun_tblY_lt_p256 M.fwd6 M.sg1.dOut hfwdTblY0 7 (Nat.le_refl 7) i
      (if h0 : i = 0 then .inl h0 else .inr ⟨by omega, hi⟩)
  have hwin64Eq : M.win64 = ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY 0 := hw64Eq
  have hw0Acc : AccLt M.win0Dbl4.accOut := by
    rw [hw0Eq]
    exact (mkDbl4_lt (ecdh4WordsVal inp.1) 0 M.bwd7.tblX M.bwd7.tblY
      (ecdh4MainAcc (ecdh4WordsVal inp.1) M.bwd7.tblX M.bwd7.tblY dMain) hbwd7Lt.2.1 htY).2.2.2
  have hd1Bnd : M.dbl1Step.yIn < 2 ^ 256 ∧ M.dbl1Step.zIn < 2 ^ 256 ∧
      M.dbl1Step.aPreA < 2 ^ 256 ∧ M.dbl1Step.aPreT < 2 ^ 256 := by
    rw [hd1Eq]
    have hd1 := mkDblStep_lt M.win0Dbl4.accOut
      (ecdh4Mul (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).1
                (calcAPre M.win0Dbl4.accOut.x M.win0Dbl4.accOut.zsq).2)
      false hw0Acc (ecdh4Mul_lt _ _)
    exact ⟨hd1.2.1, hd1.2.2.1, hd1.2.2.2.2.2.2.2.2.2.2.2.2.1, hd1.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  exact core2_stripPureOps_of inp M hV.2.2.1 hpyLt hs1Lt hs2Lt hfwd6Eq hinv8Lt hbwd7Eq
    htY0 hwin64Eq hd1Bnd

/-- **Core 2 Stripped IO-Op Match (`core2_stripPureOps`):**
Stripping pure instructions from `core2FullTrace inp` yields `chainIoOps (ecdh4Chain inp) 2`. -/
theorem core2_stripPureOps (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    stripPureOps (core2FullTrace inp) = chainIoOps (ecdh4Chain inp) 2 := by
  have htr : core2FullTrace inp =
      core2FullTraceOf (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.2)
        (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2)) := rfl
  have hch : ecdh4Chain inp =
      ecdh4ChainOf inp
        (mkEcdh4ModelAux 63 (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2)) := rfl
  rw [htr, hch]
  exact mkEcdh4ModelAux_c2_strip 63 inp hV

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
