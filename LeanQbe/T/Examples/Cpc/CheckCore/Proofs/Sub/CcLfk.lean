/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Cc
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk1
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LfkScale
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk2
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk3
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk4
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LiaBb
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard

/-!
# Shared `CC01`, `LFK1`/`ORD1`, & `LIA B&B` Segment Implementation (`Sub.CcLfk`)

Assembles `cpc_lin_accum_expr_wp`, `cpc_match_lfk_atom_wp`, and all 24 verified C0 sub-checker
functions in `cpc_sub_cc_lfk_fns` (`cpc_check_sub_cc` `0x0082`, `cpc_check_sub_lfk` `0x0084`
`flags = 0/1`, and `cpc_check_sub_lia_bb` `0x0087` `flags = 0`) into the unified segment
certificate `cpcSubCcLfk_tableImpl` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

private theorem lfk_sub_lt_succ {n a : Nat} (h : a < n) : n - (a + 1) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem lfk_eq_of_lt_succ {i j : Nat} (h1 : i < j + 1) (h2 : ¬ i < j) : i = j :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem lfk_mul2_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have hm := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hm
private theorem lfk_mul16_add8_lt {a b : Nat} (h : a < b) (hb : b < 2 ^ 60) :
    16 * a + 8 < 2 ^ 64 := by
  have hm := Nat.mul_le_mul_left 16 (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 8 < 16) _)
    (Nat.le_trans hm (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (by decide))
      (by decide))))
private theorem lfk_sub_toInt_exact {a b : BitVec 64}
    (ha1 : -0x10000000000000 < a.toInt) (ha2 : a.toInt < 0x10000000000000)
    (hb1 : -0x10000000000000 < b.toInt) (hb2 : b.toInt < 0x10000000000000) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hlo : -4611686018427387904 ≤ a.toInt - b.toInt :=
    Int.le_of_lt (Int.lt_trans (by decide) (Int.lt_trans
      (Int.sub_lt_sub_left hb2 (-0x10000000000000 : Int)) (Int.sub_lt_sub_right ha1 b.toInt)))
  have hhi : a.toInt - b.toInt < 4611686018427387904 :=
    Int.lt_trans (Int.lt_trans (Int.sub_lt_sub_right ha2 b.toInt)
      (Int.sub_lt_sub_left hb1 (0x10000000000000 : Int))) (by decide)
  exact bv64_sub_toInt_exact hlo hhi
private theorem lfk_neg_toInt_exact {a : BitVec 64}
    (ha1 : -0x10000000000000 < a.toInt) (ha2 : a.toInt < 0x10000000000000) :
    (-a).toInt = -a.toInt :=
  bv64_neg_toInt_exact (Int.lt_trans (by decide) ha1) (Int.lt_trans ha2 (by decide))
private theorem lfk_bv64_add_small_lt {a : BitVec 64} {k : Nat} (ha : a.toNat + k < 2 ^ 64)
    (hk : k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt ha]
private theorem lfk_bit01_le1 (x : BitVec 64) : (x &&& 1#64).toNat ≤ 1 := by
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

section LfkComb
variable {Γ : Env} {rs : List Ty} {t t1 t2 t3 : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem lfk_join1 {body : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (P : Val t → Mem 64 → Prop)
    (hbody : ∀ a m', P a m' → wp Γ Q X (body (a, ())) m')
    (hentry : ∀ J : Cont [t], (∀ a m', P a m' → J (a, ()) m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp (fun x m' => P x.1 m') (fun x m' hp => by rcases x with ⟨a, ⟨⟩⟩; exact hbody a m' hp)
    (fun J hJ => hentry J fun a m' hp => hJ (a, ()) m' hp)
private theorem lfk_join1_ex {α : Type _} {body : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (P : Val t → α → Mem 64 → Prop)
    (hbody : ∀ a w m', P a w m' → wp Γ Q X (body (a, ())) m')
    (hentry : ∀ J : Cont [t], (∀ a w m', P a w m' → J (a, ()) m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp (fun x m' => ∃ w, P x.1 w m')
    (fun x m' hp => by rcases x with ⟨a, ⟨⟩⟩; rcases hp with ⟨w, hp⟩; exact hbody a w m' hp)
    (fun J hJ => hentry J fun a w m' hp => hJ (a, ()) m' ⟨w, hp⟩)
private theorem lfk_join0_ex {α : Type _} {body : Tup Val [] → Expr Val Cont rs}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : α → Mem 64 → Prop)
    (hbody : ∀ w m', P w m' → wp Γ Q X (body ()) m')
    (hentry : ∀ J : Cont [], (∀ w m', P w m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp (fun _ m' => ∃ w, P w m')
    (fun x m' hp => by rcases x with ⟨⟩; rcases hp with ⟨w, hp⟩; exact hbody w m' hp)
    (fun J hJ => hentry J fun w m' hp => hJ () m' ⟨w, hp⟩)
private theorem lfk_join0_ex2 {α β : Type _} {body : Tup Val [] → Expr Val Cont rs}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : α → β → Mem 64 → Prop)
    (hbody : ∀ u v m', P u v m' → wp Γ Q X (body ()) m')
    (hentry : ∀ J : Cont [], (∀ u v m', P u v m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp (fun _ m' => ∃ u v, P u v m')
    (fun x m' hp => by rcases x with ⟨⟩; rcases hp with ⟨u, v, hp⟩; exact hbody u v m' hp)
    (fun J hJ => hentry J fun u v m' hp => hJ () m' ⟨u, v, hp⟩)
private theorem lfk_join1_mem {body : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (P : Val t → Prop)
    (hbody : ∀ a, P a → wp Γ Q X (body (a, ())) m)
    (hentry : ∀ J : Cont [t], (∀ a, P a → J (a, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_mem (fun x => P x.1) (fun x hp => by rcases x with ⟨a, ⟨⟩⟩; exact hbody a hp)
    (fun J hJ => hentry J fun a hp => hJ (a, ()) hp)
private theorem lfk_join2_mem {body : Tup Val [t1, t2] → Expr Val Cont rs}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs} (P : Val t1 → Val t2 → Prop)
    (hbody : ∀ a b, P a b → wp Γ Q X (body (a, b, ())) m)
    (hentry : ∀ J : Cont [t1, t2], (∀ a b, P a b → J (a, b, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t1, t2]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_mem (fun x => P x.1 x.2.1)
    (fun x hp => by rcases x with ⟨a, b, ⟨⟩⟩; exact hbody a b hp)
    (fun J hJ => hentry J fun a b hp => hJ (a, b, ()) hp)
private theorem lfk_join3_mem {body : Tup Val [t1, t2, t3] → Expr Val Cont rs}
    {entry : Tup Cont [[t1, t2, t3]] → Expr Val Cont rs} (P : Val t1 → Val t2 → Val t3 → Prop)
    (hbody : ∀ a b c, P a b c → wp Γ Q X (body (a, b, c, ())) m)
    (hentry : ∀ J : Cont [t1, t2, t3], (∀ a b c, P a b c → J (a, b, c, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t1, t2, t3]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_mem (fun x => P x.1 x.2.1 x.2.2.1)
    (fun x hp => by rcases x with ⟨a, b, c, ⟨⟩⟩; exact hbody a b c hp)
    (fun J hJ => hentry J fun a b c hp => hJ (a, b, c, ()) hp)
private theorem lfk_join_eq_mem {body : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t) (hbody : wp Γ Q X (body (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_mem (fun x => x.1 = v)
    (fun x h => by rcases x with ⟨a, ⟨⟩⟩; dsimp only at h; rw [h]; exact hbody)
    (fun J hJ => hentry J (hJ (v, ()) rfl))
private theorem lfk_join_eq2_mem {body : Tup Val [t1, t2] → Expr Val Cont rs}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs} (v1 : Val t1) (v2 : Val t2)
    (hbody : wp Γ Q X (body (v1, v2, ())) m)
    (hentry : ∀ J : Cont [t1, t2], J (v1, v2, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t1, t2]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_mem (fun x => x.1 = v1 ∧ x.2.1 = v2)
    (fun x h => by rcases x with ⟨a, b, ⟨⟩⟩; dsimp only at h; rw [h.1, h.2]; exact hbody)
    (fun J hJ => hentry J (hJ (v1, v2, ()) ⟨rfl, rfl⟩))
private theorem lfk_loop1 {body : Tup Cont [[t]] → Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (I : Val t → Mem 64 → Prop) (M : Val t → Nat)
    (hentry : ∀ J : Cont [t], (∀ a m', I a m' → J (a, ()) m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t]) a m', I a m' →
      (∀ a' m'', M a' < M a → I a' m'' → J (a', ()) m'') → wp Γ Q X (body (J, ()) (a, ())) m') :
    wp Γ Q X (.group (sig := [[t]]) (fun J => .cons (body J) .nil) entry) m :=
  wp_loop_inv (ts := [t]) (fun x m' => I x.1 m') (fun x _ => M x.1)
    (fun J hJ => hentry J fun a m' h => hJ (a, ()) m' h) (fun J x m' h ih => by
      rcases x with ⟨a, ⟨⟩⟩; exact hbody J a m' h fun a' m'' hd h' => ih (a', ()) m'' hd h')
private theorem lfk_loop2 {body : Tup Cont [[t1, t2]] → Tup Val [t1, t2] → Expr Val Cont rs}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (I : Val t1 → Val t2 → Mem 64 → Prop) (M : Val t1 → Val t2 → Nat)
    (hentry : ∀ J : Cont [t1, t2], (∀ a b m', I a b m' → J (a, b, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t1, t2]) a b m', I a b m' →
      (∀ a' b' m'', M a' b' < M a b → I a' b' m'' → J (a', b', ()) m'') →
      wp Γ Q X (body (J, ()) (a, b, ())) m') :
    wp Γ Q X (.group (sig := [[t1, t2]]) (fun J => .cons (body J) .nil) entry) m :=
  wp_loop_inv (ts := [t1, t2]) (fun x m' => I x.1 x.2.1 m') (fun x _ => M x.1 x.2.1)
    (fun J hJ => hentry J fun a b m' h => hJ (a, b, ()) m' h) (fun J x m' h ih => by
      rcases x with ⟨a, b, ⟨⟩⟩; exact hbody J a b m' h fun a' b' m'' hd h' =>
        ih (a', b', ()) m'' hd h')
end LfkComb
private theorem cpc_lin_accum_unify {P : Prop} {pW : Val i64} {rT : Val i32}
    {scale vmP nvS fscr : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSpec : cpcLinAccumExprSpec (pW, rT, scale, vmP, nvS, fscr, ()) m Q X)
    (hk : let nVars := (nvS &&& 0xFFFFFFFF#64).toNat
      let aS := ((nvS >>> 32) &&& 1#64).toNat; let fmBv := (nvS >>> 33) &&& 1#64
      ∀ (wfMode : WfMode) (p0 in0Len pC certLen workLen : BitVec 64)
        (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
        (aSr : Array SmtSort) (aSy : Array (SymKind × FunSig)) (aNd : Array ValidNodeInfo)
        (st : CpcState) (vmO rB : Nat) (pS : BitVec 64) (aW0 : List (BitVec 64))
        (fMode : Option (BitVec 64 × Nat × List (BitVec 32))) (htMask : BitVec 64)
        (F : Mem 64 → Prop),
        let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
        RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd →
        pW.toNat + workLen.toNat < 2 ^ 64 →
        st = mkExpectedCpcState p0 in0Len pC certLen pW workLen p c st.cur_depth →
        0 < nVars → nVars ≤ 0x04000001 → aS ≤ 1 → rT.toNat < d.nNodes →
        (if aS = 0 then d.nodeSortExt rT.toNat = .int
         else d.nodeSortExt rT.toNat = .int ∨ d.nodeSortExt rT.toNat = .real) →
        vmP = pC + BitVec.ofNat 64 (auxOff + vmO) →
        auxOff + vmO + 4 * (1 + nVars) ≤ cert.length → aW0.length = nVars →
        (∀ w ∈ aW0, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) →
        pS.toNat + 8 * nVars + rB = pW.toNat + workLen.toNat →
        (fmBv = 0#64 → fMode = none ∧ pS = fscr ∧ htMask = 0#64) →
        (fmBv ≠ 0#64 → ∃ htCap htWs, fMode = some (fscr, htCap, htWs) ∧
          16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧
          htMask = BitVec.ofNat 64 (htCap - 1) ∧
          pS = fscr + BitVec.ofNat 64 (1056 + 4 * htCap) ∧
          ∃ nd0 ovf0 dirty0, (array (t := i64) fscr
            [BitVec.ofNat 64 nd0, BitVec.ofNat 64 ovf0,
             BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
            (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
             array (t := i32) (fscr + 32#64) dirty0 ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
             array (t := i64) pS aW0 ⋆ region (pS + BitVec.ofNat 64 (8 * nVars)) rB ⋆ F)) m) →
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
          array (t := i64) pS aW0 ⋆ region (pS + BitVec.ofNat 64 (8 * nVars)) rB ⋆
          LFastF fMode aW0 F) m →
        (∀ (r : BitVec 64) (aW' : List (BitVec 64)) (m1 : Mem 64),
          (r = 0#64 ∨ r = 1#64) → aW'.length = nVars →
          (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW' ⋆
            region (pS + BitVec.ofNat 64 (8 * nVars)) rB ⋆ LFastF fMode aW' F) m1 →
          (r = 1#64 →
            (∀ w ∈ aW', -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
            let vmT := auxVmapTids (cert.drop (auxOff + vmO)) 1 (nVars - 1)
            (if aS = 0 then ∀ ival, IsIntHom d ival →
                linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat) (aW'.map BitVec.toInt) =
                linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) +
                  scale.toInt * ival rT.toNat
             else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
                IsRealHom d ival rval →
                let nval (t : Nat) : R := if d.nodeSortExt t == .int then RealField.ofInt (ival t)
                  else rval t
                linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW'.map BitVec.toInt) =
                linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) +
                  RealField.ofInt scale.toInt * nval rT.toNat)) →
          Q (r, ()) m1) → P) : P := by
  unfold cpcLinAccumExprSpec at hSpec; by_cases hfm : ((nvS >>> 33) &&& 1#64) = 0#64
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c, aSr, aSy,
      aNd, st, vmO, aW0, rB, F, hctx, hwFit, hstEq, hnvPos, hnvLe0, hasLe, hrootLt, hrootSort,
      hvmPtr, hvmBnd, ha0L, ha0B, _, hscrEnd, hm, hQ⟩
    exact hk wfMode p0 in0Len pC certLen workLen in0 cert p rom c aSr aSy aNd st vmO rB fscr aW0
      none 0#64 F hctx hwFit hstEq hnvPos hnvLe0 hasLe hrootLt hrootSort hvmPtr hvmBnd ha0L ha0B
      hscrEnd (fun _ => ⟨rfl, rfl, rfl⟩) (fun hne => absurd hfm hne) hm hQ
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c, aSr, aSy,
      aNd, st, vmO, htCap, nd0, ovf0, rB, dirty0, htWs, aW0, F, hctx, hwFit, hstEq, hnvPos, hnvLe0,
      hasLe, hrootLt, hrootSort, hvmPtr, hvmBnd, ⟨hhtLo, hhtHi, hnd0, hovf0, hd0L, hhtL, ha0L, _,
      hfscrEnd⟩, hcov0, ha0B, hm, hQ⟩
    let accOff := 1056 + 4 * htCap; let pS := fscr + BitVec.ofNat 64 accOff
    have haccLt : accOff < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hhtHi) 1056) (by decide)
    have hsumEnd : fscr.toNat + accOff + 8 * (nvS &&& 0xFFFFFFFF#64).toNat + rB =
        pW.toNat + workLen.toNat := by
      dsimp only [accOff]; rw [Nat.add_assoc fscr.toNat, ← hfscrEnd]
    have hpSN : pS.toNat = fscr.toNat + accOff := lfk_bv64_add_small_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ rB)) (hsumEnd.symm ▸ hwFit)) haccLt
    have hregP : fscr + BitVec.ofNat 64 (accOff + 8 * (nvS &&& 0xFFFFFFFF#64).toNat) =
        pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat) := by
      dsimp only [pS]; rw [ptr_add_ofNat_assoc]
    unfold LfkFastScrAt at hm; dsimp only at hm; rw [hregP] at hm
    refine hk wfMode p0 in0Len pC certLen workLen in0 cert p rom c aSr aSy aNd st vmO rB pS aW0
      (some (fscr, htCap, htWs)) (BitVec.ofNat 64 (htCap - 1)) F hctx hwFit hstEq hnvPos hnvLe0
      hasLe hrootLt hrootSort hvmPtr hvmBnd ha0L ha0B (hpSN.symm ▸ hsumEnd)
      (fun h0 => absurd h0 hfm) (fun _ => ⟨htCap, htWs, rfl, hhtLo, hhtHi, hhtL, rfl, rfl,
        nd0, ovf0, dirty0, by fperm hm⟩) ?_ ?_
    · have hmF : (LFastF (some (fscr, htCap, htWs)) aW0 F ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
          bytes pW st.toBytes ⋆ array (t := i64) pS aW0 ⋆
          region (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat)) rB)) m :=
        sep_lfast_intro hnd0 hovf0 hd0L hcov0 (by fperm hm)
      fperm hmF
    · intro r aW' m1 hr01 ha'L hm1 hrOk
      have hm1' : (LFastF (some (fscr, htCap, htWs)) aW' F ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
          bytes pW st.toBytes ⋆ array (t := i64) pS aW' ⋆
          region (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat)) rB)) m1 := by fperm hm1
      rcases sep_lfast_elim hm1' with ⟨nd', ovf', dirty', hnd', hovf', hd'L, hcov', hm1'⟩
      refine hQ r nd' ovf' dirty' aW' m1 hr01 hnd' hovf' hd'L ha'L hcov' ?_ hrOk
      unfold LfkFastScrAt; dsimp only; rw [hregP]; fperm hm1'
local fc_recipe! cclfk_ret0 (herr h) :=
  "c0_hsplit_nobound; · c0fg; exact $herr\nrevert hc; intro $h"
local fc_recipe! cclfk_ret0_ (herr) := "c0_hsplit_nobound; · c0fg; exact $herr\nclear hc"
local fc_recipe! cclfk_ret0_r (herr h) :=
  "c0_hsplit_nobound; rotate_left; · c0fg; exact $herr\nrevert hc; intro $h"
local fc_recipe! step_lin_accum_bin (hJe hJs isSub hSc hopArg) := "
  frecipe cclfk_ret0_r ($hJe () trivial) har2B; frecipe cclfk_ret0_r ($hJe () trivial) hopBB
  frecipe cclfk_ret0 hret0_L hsp2B
  have har2 : (nr).ar = .inline2 :=
    (arity_of_op_ar (hfNr).2.2.2 (beq_iff_eq.mpr har2B) (by decide)).2.1 rfl
  have hopB := norm_op_cases (hfNr).2.2.1 hnorm (beq_iff_eq.mpr hopBB) rfl ($hopArg)
  have hsp2Le : (sp1).toNat + 2 ≤ sCp :=
    lfk_sp_sub1_add_le hspPos hspLe hsCpLt60 (by decide) (by rw [hcVE] at hsp2B; exact hsp2B)
  have hsp1p1Lt : (sp1).toNat + 1 < sCp := Nat.lt_of_succ_le hsp2Le
  have hsp1p1Odd : 2 * ((sp1).toNat + 1) + 1 < (sW).length :=
    (hsL).symm ▸ lfk_mul2_add1_lt hsp1p1Lt
  have hsp1p1Off := lfk_mul16_add8_lt hsp1p1Lt hsCpLt60
  have hsp1p1Mul16 : 16 * ((sp1).toNat + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) hsp1p1Off
  refine wp_st_a0 (nid := (tid).toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE hsp1OddLt
    hsp1OffOk hmDL hmStkL fun addr1 m1 haddr1 hm1 => ?_
  refine wp_st_u64 sB (2 * (sp1).toNat + 1) (by rw [List.length_set]; exact hsp1OddLt) hm1 haddr1
    fun m2 hm2 => ?_
  dsimp only [Arg.val] at hm2; c0fg
  refine wp_load_nr_a1 hdag (by fperm hm2) (nid := (tid).toNat) (by rw [hnbEq]; exact htL)
    (congrArg (_ + ·) rfl) ?_
  c0fg; refine wp_st_u64 sB (2 * ((sp1).toNat + 1))
    (by simp only [List.length_set]; exact Nat.lt_of_succ_lt hsp1p1Odd) hm2
    (by dsimp only [Arg.val]; rw [← hsp1_1]
        exact stk_addr_even hsPE (by rw [hsp1_1]; exact hsp1p1Mul16)) fun m3 hm3 => ?_
  dsimp only [Arg.val] at hm3; c0fg
  refine wp_st_u64 sB (2 * ((sp1).toNat + 1) + 1) (by simp only [List.length_set]; exact hsp1p1Odd)
    hm3 (by dsimp only [Arg.val]; rw [← hsp1_1]
            exact stk_addr_odd hsPE (by rw [hsp1_1]; exact hsp1p1Off)) fun m4 hm4 => ?_
  dsimp only [Arg.val] at hm4; c0fg; apply $hJs; rw [hsp1_2]
  exact lstate_bin $isSub hctx htL hnr har2 hopB $hSc hsp2Le haL hsL (by fperm hm4) haccB hstkK1
    hpop"
private theorem lfk_sp_sub1_add_le {sp : BitVec 64} {k sCp : Nat}
    (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ sCp) (hsCp : sCp < 2 ^ 60) (hk : k < 2 ^ 32)
    (h : ¬sCp < (2 ^ 64 - (1 : BitVec 64).toNat + sp.toNat + k) % 2 ^ 64) :
    (sp - (1 : Val i64)).toNat + k ≤ sCp := by
  have h1 := cpc_bv64_sub1_toNat hspPos
  have heq : 2 ^ 64 - (1 : BitVec 64).toNat + sp.toNat + k = 2 ^ 64 + (sp.toNat - 1 + k) := by
    have hge1 : 1 ≤ 2 ^ 64 := by decide
    have hsp : 2 ^ 64 - 1 + sp.toNat = 2 ^ 64 + (sp.toNat - 1) := by
      conv => lhs; rw [← Nat.sub_add_cancel hspPos, Nat.add_comm (sp.toNat - 1) 1,
        ← Nat.add_assoc, Nat.sub_add_cancel hge1]
    change 2 ^ 64 - 1 + sp.toNat + k = _; rw [hsp, Nat.add_assoc]
  have hlt : sp.toNat - 1 + k < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) hspLe) hsCp) hk)
      (by decide)
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at h
  rw [h1]; exact Nat.le_of_not_lt h
private theorem lfk_norm_op_eq {in0 cert : List UInt8} {tid : Nat} {nr : NodeRec}
    (hf : ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = nr.op.toNat)
    (opR : NodeOp) {k : BitVec 32}
    (hb : ((rawNodeRec in0 cert tid).op_ar &&& 65535) = k)
    (hk : k.toNat = opR.toUInt16.toNat) : nr.op = opR.toUInt16 := by
  have h1 := congrArg BitVec.toNat hb
  change ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = _ at h1
  rw [hf, hk] at h1; exact UInt16.toNat_inj.mp h1
private theorem lfk_eff_neg_false {negBv : BitVec 64} (h0 : negBv = 0#64) :
    (negBv != 0#64) = false := by subst h0; rfl
private theorem lfk_eff_neg_true {negBv : BitVec 64} (h01 : negBv = 0#64 ∨ negBv = 1#64)
    (hne : negBv ≠ 0#64) : (negBv != 0#64) = true := by
  rcases h01 with rfl | rfl; exact absurd rfl hne; rfl
private def LfkMulChildPost (d : DagView) (in0 cert : List UInt8) (tid : Nat) (nr : NodeRec)
    (nvS sc nenc : Val i64) (child : Val i32) : Prop :=
  ∃ isC1 : Bool, (nenc >>> 1).toNat < 0x20000000000000 ∧
    child = (if isC1 then (rawNodeRec in0 cert tid).a0 else (rawNodeRec in0 cert tid).a1) ∧
    let ch := if isC1 then nr.a1.toNat else nr.a0.toNat
    let pv : Int := ((nenc >>> 1).toNat : Int) - 0x10000000000000
    if ((nvS >>> OfNat.ofNat 32) &&& 1#64) = 0#64 then
      d.nodeSortExt ch = .int ∧ ∀ ival, IsIntHom d ival → sc.toInt * ival ch = pv
    else
      (d.nodeSortExt ch = .int ∧ ∀ ival, IsIntHom d ival → sc.toInt * ival ch = pv) ∨
      (d.nodeSortExt ch = .real ∧ ∀ (R : Type) [RealField R]
        (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
        RealField.ofInt sc.toInt * rval ch = RealField.ofInt pv)
local fc_recipe! step_lin_accum_norm_op := "
  c0_hsplit_nobound
  · have hasNe : aS ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
    refine wp_fwd_P1 (fun o m' => m' = ml ∧ NormOpOk d in0 cert aS (tid).toNat nr o)
      (fun x _ ⟨hm', hx⟩ => hm' ▸ hJnorm x hx) fun _ hJsp => ?_
    have hnp := hnodePack (tid).toNat (by rw [haNodesSz]; exact htL)
    refine wp_call_node_spack hSpack
      (by dsimp only [Arg.val]; rwa [hstIn0, hstCert])
      (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; exact hmDL)
      (by dsimp only [Arg.val]; rw [hnbEq]; exact htL)
      (by dsimp only [Arg.val]; exact hnp.1) ?_
    have hspMatch : SortPackMatches ((d).nodeSortExt (tid).toNat)
        (rawNodeSpack in0 cert (tid).toNat) := hnp.2.2
    c0_hsplit_nobound
    · have hneI : (d).nodeSortExt (tid).toNat ≠ .int :=
        fun hI => hc (hspMatch.2.1.mpr hI)
      have htIR : (d).nodeSortExt (tid).toNat = .int ∨
          (d).nodeSortExt (tid).toNat = .real := by
        have h1 := (htS).2; simp only [hasNe, ↓reduceIte] at h1; exact h1
      have htR : (d).nodeSortExt (tid).toNat = .real := htIR.resolve_left hneI
      refine wp_fwd_P1 _ hJsp fun _ hJr1 => ?_
      c0_hsplit_nobound
      · c0fg; exact hJr1 _ _
          ⟨rfl, Or.inr ⟨hasNe, htR, Or.inr (Or.inl ⟨lfk_norm_op_eq (hfNr).2.2.1 _ hc rfl, rfl⟩)⟩⟩
      · refine wp_fwd_P1 _ hJr1 fun _ hJr2 => ?_
        c0_hsplit_nobound
        · c0fg; exact hJr2 _ _
            ⟨rfl, Or.inr ⟨hasNe, htR, Or.inr (Or.inr (Or.inl
              ⟨lfk_norm_op_eq (hfNr).2.2.1 _ hc rfl, rfl⟩))⟩⟩
        · refine wp_fwd_P1 _ hJr2 fun _ hJr3 => ?_
          c0_hsplit_nobound
          · c0fg; exact hJr3 _ _
              ⟨rfl, Or.inr ⟨hasNe, htR, Or.inr (Or.inr (Or.inr
                ⟨lfk_norm_op_eq (hfNr).2.2.1 _ hc rfl, rfl⟩))⟩⟩
          · frecipe cclfk_ret0_r hret0_L hRN
            c0fg; exact hJr3 _ _
              ⟨rfl, Or.inr ⟨hasNe, htR, Or.inl ⟨lfk_norm_op_eq (hfNr).2.2.1 _ hRN rfl, rfl⟩⟩⟩
    · c0fg; exact hJsp _ _ ⟨rfl, Or.inl ⟨hspMatch.2.1.mp hc, rfl⟩⟩
  · have has0 : aS = 0 := congrArg BitVec.toNat hc
    have htI : (d).nodeSortExt (tid).toNat = .int := by
      have h1 := (htS).2; simp only [has0, ↓reduceIte] at h1; exact h1
    c0fg; exact hJnorm _ (Or.inl ⟨htI, rfl⟩)"
private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ}
    (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem wp_let_tail4 {α β γ δ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → δ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ} {d : δ}
    (h : ∀ k1 k2 k3 k4, a = k1 → b = k2 → c = k3 → d = k4 → wp Γ Q X (f k1 k2 k3 k4) m) :
    wp Γ Q X (f a b c d) m := h a b c d rfl rfl rfl rfl
private c0_subexpr_slice! linAccumSlice from cpc_lin_accum_expr_body at []
  cut [kLinExit at [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group,
         body 0],
       kLinNode at [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, entry,
         to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_group, entry, to_jnz, jnzT,
         after_call "cpc_lin_scale_const", to_group, entry, to_jnz, jnzF],
       kLinVloop at [to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, entry,
         to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_group, entry]]
private theorem cpc_lin_accum_expr_wp (Γ : Env) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack"
    cpcNodeSpackSpec) (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) (hScaleC : Γ.Has "cpc_lin_scale_const" cpcLinScaleConstSpec) : ∀ xs
    m Q X, cpcLinAccumExprSpec xs m Q X → Func.wp Γ cpc_lin_accum_expr_body xs m Q X := by
  rintro ⟨pW, rT, scale, vmP, nvS, fscr, ⟨⟩⟩ m Q X hSpec
  let nVars := (nvS &&& 0xFFFFFFFF#64).toNat
  let aS := ((nvS >>> 32) &&& 1#64).toNat; let fmBv := (nvS >>> 33) &&& 1#64
  refine cpc_lin_accum_unify hSpec fun wfMode p0 in0Len pC certLen workLen in0 cert p rom c
    aSr aSy aNd st vmO rB pS aW0 fMode htMask F hctx hwFit hstEq hnvPos hnvLe0 hasLe hrootLt
    hrootSort hvmPtr hvmBnd ha0L ha0B hscrEnd hSlowInfo hFastInfo hm hQ => ?_
  have hnvLe : (nvS &&& 0xFFFFFFFF#64).toNat ≤ 0x04000001 := Nat.le_trans hnvLe0 (by decide)
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
  let vmT := auxVmapTids (cert.drop (auxOff + vmO)) 1 (nVars - 1)
  have hsCpLt60 : sCp < 2 ^ 60 := by
    have hrBLt : rB < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (hscrEnd.symm ▸ hwFit)
    exact Nat.div_lt_of_lt_mul (show rB < 16 * 2 ^ 60 from hrBLt)
  have hret0_init : Q (0#64, ()) m :=
    hQ 0#64 aW0 m (Or.inl rfl) ha0L hm (fun h => absurd h (by decide))
  rcases rawDagCtx_bounds hctx with ⟨htotN_lt, hcertFit, hnbEq, haNodesSz, hnodePack⟩
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  have hstIn0 : st.in0_ptr = p0 := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = pC := by rw [hstEq]; rfl
  have hstWlen : st.work_len = workLen := by rw [hstEq]; rfl
  have hmSt : (bytes pW st.toBytes ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆
        region sB rB ⋆ LFastF fMode aW0 F)) m := by fperm hm
  fsplit_wp linAccumSlice_eq
  refine wp_let_tail3 fun kLinExit kLinNode kLinVloop hkLinExit hkLinNode hkLinVloop => ?_
  unfold linAccumSlice; refine wp_load_state_0 hmSt rfl ?_; c0fg
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0fg; refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide)
    st.slice_work_len ?_; c0fg
  refine lfk_join_eq2_mem pS htMask ?_ (fun _ hJfm => ?_)
  · frecipe cclfk_ret0_ hret0_init; frecipe cclfk_ret0 hret0_init hcapGe4B
    let rsP : Val i64 := pS + (nvS &&& 4294967295) <<< OfNat.ofNat 3
    have hcap := l_cap (pW := pW) (wlen := st.work_len) (pS := pS) (nvS := nvS) hnvLe
      (hstWlen ▸ hwFit) (hstWlen ▸ hscrEnd)
    have hsPE := hcap.1; have hsBF := hcap.2.1; have hcVE := hcap.2.2
    have hcapGe4 : 4 ≤ sCp := by rw [hcVE] at hcapGe4B; exact Nat.le_of_not_lt hcapGe4B
    obtain ⟨stkWs0, hs0L, hmCarved⟩ := carve_stk (m := m) hsBF (by fperm hm)
    clear hmSt hm
    let S := LState d p0 pC pW pS in0 cert st vmT rT.toNat scale.toInt nVars aS rB aW0 fMode F
    have hret0_state : ∀ {spS : Nat} {mS : Mem 64}, S spS mS → Q (0#64, ()) mS := by
      rintro spS mS ⟨_, accS, stkS, haccSLen, hstkSLen, hmS, _, _, _⟩; unfold LMem at hmS
      have hr := uncarve_stk (m := mS) hsBF hstkSLen (by fperm hmS)
      exact hQ 0#64 accS mS (Or.inl rfl) haccSLen (by fperm hr) (fun h => absurd h (by decide))
    have hmStk0 : (array (t := i64) sB stkWs0 ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      array (t := i64) pS aW0 ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆
      LFastF fMode aW0 F)) m := by fperm hmCarved
    clear hmCarved; c0fg
    have h0LtS : 0 < stkWs0.length := hs0L.symm ▸ Nat.lt_of_lt_of_le (by decide : 0 < 8)
      (Nat.mul_le_mul_left 2 hcapGe4)
    have h1LtS : 1 < stkWs0.length := hs0L.symm ▸ Nat.lt_of_lt_of_le (by decide : 1 < 8)
      (Nat.mul_le_mul_left 2 hcapGe4)
    refine wp_st_u64 sB 0 h0LtS hmStk0 (by dsimp only [Arg.val, rsP]; rw [hsPE]; rfl)
      fun m1 hmStk1 => ?_
    clear hmStk0; dsimp only [Arg.val] at hmStk1; c0fg
    refine wp_st_u64 sB 1 (by rw [List.length_set]; exact h1LtS) hmStk1
      (by dsimp only [Arg.val, rsP]; rw [hsPE]; rfl) fun m2 hmStk2 => ?_
    clear hmStk1; dsimp only [Arg.val] at hmStk2
    have hmSt2 : (bytes pW st.toBytes ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆
      array (t := i64) sB ((stkWs0.set 0 (BitVec.setWidth 64 rT)).set 1 scale) ⋆ region (sB +
      BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ LFastF fMode aW0 F)) m2 := by fperm hmStk2
    clear hmStk2; c0fg; refine wp_load_state_u32 108 hmSt2 (congrArg (_ + ·) rfl)
      (by decide) st.slice_total_nodes ?_; c0fg
    refine lfk_loop2 (fun sp _ ml => S sp.toNat ml) (fun _ budget => budget.toNat)
      (fun _ hJw => by
        c0fg; exact hJw _ _ m2 (lstate_init hcapGe4 ha0L hs0L hmSt2 ha0B ⟨hrootLt, hrootSort⟩))
      (fun _ sp budget ml hState ih => ?_)
    refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJexit => ?_)
    · rw [← hkLinExit]; refine lfk_join_eq_mem (if sp = 0#64 then 1#64 else 0#64)
        (by fsteps_straight; exact lstate_exit hsBF hState hQ) (fun _ hJr => ?_)
      c0_hsplit_nobound
      · have h0 : sp = 0#64 := hc; c0fg; simp only [h0, ↓reduceIte] at hJr; exact hJr
      · have hne : sp ≠ 0#64 := hc; c0fg; simp only [hne, ↓reduceIte] at hJr; exact hJr
    · frecipe cclfk_ret0_r (hJexit () trivial) hspPos
      frecipe cclfk_ret0_r (hJexit () trivial) hbudPos
      have hret0_L : Q (0#64, ()) ml := hret0_state hState
      have hspLe := hState.1; rcases hState.2 with ⟨aW, sW, hSt⟩
      have haL := hSt.1; have hsL := hSt.2.1; have hmL := hSt.2.2.1
      have haccB := hSt.2.2.2.1; have hstkK := hSt.2.2.2.2.1; have hcons := hSt.2.2.2.2.2
      have hrv := rot_views hmL; have hmStkL := hrv.1; have hmAccL := hrv.2.1
      have hmDL := hrv.2.2.2
      let budget1 : Val i64 := budget - 1; let sp1 : Val i64 := sp - 1
      have hspSub1 : (sp - 1).toNat = sp1.toNat := rfl; have hstkCapDef : sCp = rB / 16 := rfl
      have hbud1 : budget1.toNat = budget.toNat - 1 := cpc_bv64_sub1_toNat hbudPos
      have hsp1 : sp1.toNat = sp.toNat - 1 := cpc_bv64_sub1_toNat hspPos
      have hsp1LtSp : sp1.toNat < sp.toNat := hsp1.symm ▸ Nat.sub_lt hspPos (by decide)
      have hsp1LtCap : sp1.toNat < sCp := Nat.lt_of_lt_of_le hsp1LtSp hspLe
      have hsp1OffOk : 16 * (sp - 1).toNat + 8 < 2 ^ 64 := lfk_mul16_add8_lt hsp1LtCap hsCpLt60
      have hsp1OddLt : 2 * sp1.toNat + 1 < sW.length := hsL.symm ▸ lfk_mul2_add1_lt hsp1LtCap
      have hsp1EvLt : 2 * sp1.toNat < sW.length := Nat.lt_of_succ_lt hsp1OddLt
      have hsp1Mul16 : 16 * (sp - 1).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) hsp1OffOk
      c0fg; refine wp_ld_u64 sB (2 * sp1.toNat) hsp1EvLt hmStkL (stk_addr_even hsPE hsp1Mul16) ?_
      c0fg; refine wp_ld_u64 sB (2 * sp1.toNat + 1) hsp1OddLt hmStkL
        (stk_addr_odd hsPE hsp1OffOk) ?_
      c0_hstep_nobound; c0_hstep_nobound; jzr hret0_L, hscBdB
      let tid64 := sW.getD (2 * sp1.toNat) 0#64; let tid := BitVec.setWidth 32 tid64
      let sc := sW.getD (2 * sp1.toNat + 1) 0#64
      have hscB := bv64_bounds52_of_ugt_false (x := sc)
        (by dsimp only [Arg.val] at hscBdB; exact hscBdB)
      have hscLo := hscB.1; have hscHi := hscB.2
      have htidK0 := hstkK sp1.toNat hsp1LtSp
      have htid32 : tid.toNat = tid64.toNat := by
        dsimp only [tid]; rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_trans htidK0.1 (Nat.lt_trans htotN_lt (by decide)))
      have htL : tid.toNat < d.nNodes := by rw [htid32]; exact htidK0.1
      have htS : LSort d aS tid.toNat := by rwa [htid32]
      have hstkK1 : LStk d sW aS sp1.toNat := fun i hi => hstkK i (Nat.lt_trans hi hsp1LtSp)
      have hpop := lpop_of_cons (hsp1.symm ▸ (Nat.sub_add_cancel hspPos).symm) htid32 hcons; c0fg
      refine lfk_join1 (fun mv mlV => (mv = 0#32 ∧ ml = mlV) ∨ (mv = 1#32 ∧ S sp1.toNat mlV))
        (fun mv mlV hmvCase => ?_) (fun _ hJm => ?_)
      · refine lfk_join1 (fun sp' m' => S sp'.toNat m') (fun sp' m' hS => by
          exact ih sp' budget1 m' (hbud1.symm ▸ Nat.sub_lt hbudPos (by decide)) hS) fun _ hJc => ?_
        c0_hsplit_nobound
        · cases hmvCase with
          | inr hR => exact absurd (hc.symm.trans hR.1) (by decide)
          | inl hL =>
          rw [← hL.2]
          refine wp_scale_const hScaleC hctx hmDL hstIn0 hstCert htL
            (by dsimp only [Arg.val]; exact hasLe) fun penc hpencOk => ?_
          refine wp_fwd_P1 (fun (sp' : Val i64) (m' : Mem 64) => S sp'.toNat m') hJc
            fun _ hJc1 => ?_
          c0_hsplit_nobound
          · have hpO := hpencOk hc
            c0fg; refine wp_ld_u64 pS 0 (haL.symm ▸ hnvPos) hmAccL (by dsimp only [Arg.val]; rfl) ?_
            c0_hstep_nobound; c0_hstep_nobound; c0_hstep_nobound; jzr hret0_L, hnvBdB
            have hnvB := bv64_bounds52_of_ugt_false
              (x := aW.getD 0 0#64 +
                ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)))
              (by dsimp only [Arg.val] at hnvBdB; exact hnvBdB)
            c0fg; refine wp_st_u64 pS 0 (haL.symm ▸ hnvPos) hmAccL (by dsimp only [Arg.val]; rfl)
              fun mZ hmAccZ => ?_
            dsimp only [Arg.val] at hmAccZ; c0fg; apply hJc1
            exact lstate_const hnvPos (Nat.le_of_lt hsp1LtCap) rfl haL hsL hpO.2.2.1 hpO.1 hpO.2.1
              hnvB.1 hnvB.2 (by fperm hmAccZ) haccB hstkK1 hpop
              (by dsimp only [Arg.val] at hpO; exact hpO.2.2.2)
          · rw [← hkLinNode]; obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htL
            have hbNr := nodeRec_bounds_of_rawDagCtx hctx htL hnr
            have htNr := dag_arith_typ hctx htL hnr; have hfNr := raw_opar_nat hctx htL hnr
            have hnegSc : (-sc).toInt = -sc.toInt := lfk_neg_toInt_exact hscLo hscHi
            have hsp1_1 : ((sp - 1) + (1 : Val i64)).toNat = sp1.toNat + 1 :=
              cpc_bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ
                (Nat.lt_trans hsp1LtCap hsCpLt60)) (by decide))
            have hsp1_2 : ((sp - 1) + (2 : Val i64)).toNat = sp1.toNat + 2 :=
              lfk_bv64_add_small_lt (Nat.lt_trans (Nat.add_lt_add_right
                (Nat.lt_trans hsp1LtCap hsCpLt60) 2) (by decide)) (by decide)
            refine wp_call_node_addr hAddr hdag hmDL hstIn0 hstCert
              (by dsimp only [Arg.val]; rw [hnbEq]; exact htL) ?_
            refine wp_load_nr_op_ar hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL)
              (congrArg (_ + ·) rfl) ?_
            c0fg; refine wp_load_nr_op_ar hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL)
              (congrArg (_ + ·) rfl) ?_
            c0fg; refine wp_fwd_P1 _ hJc1 fun _ hJs => ?_
            refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJtrF => ?_
            · refine lfk_join1_mem (NormOpOk d in0 cert aS tid.toNat nr)
                (fun normOp hnorm => ?_) (fun _ hJnorm => ?_)
              · refine wp_fwd_P1 _ hJs fun _ hJs1 => ?_
                refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe1 => ?_
                · refine wp_fwd_P1 _ hJs1 fun _ hJs2 => ?_
                  refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe2 => ?_
                  · refine wp_fwd_P1 _ hJs2 fun _ hJs3 => ?_
                    refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe3 => ?_
                    · refine wp_fwd_P1 _ hJs3 fun _ hJs4 => ?_
                      refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe4 => ?_
                      · frecipe cclfk_ret0_r hret0_L har2B; frecipe cclfk_ret0_r hret0_L hopMB
                        frecipe cclfk_ret0 hret0_L hspLtB
                        have har2 : nr.ar = .inline2 :=
                          (arity_of_op_ar hfNr.2.2.2 (beq_iff_eq.mpr har2B) (by decide)).2.1 rfl
                        have hopMul := norm_op_cases hfNr.2.2.1 hnorm (beq_iff_eq.mpr hopMB) rfl
                          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
                        have hsp1Lt : sp1.toNat < sCp := by
                          rw [hcVE] at hspLtB; exact Nat.lt_of_not_ge hspLtB
                        have hchLt : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
                          rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
                          · rcases hopMul with ⟨_, ho⟩ | ⟨_, _, ho⟩ <;>
                              rw [ho] at hbad <;> exact absurd hbad (by decide)
                          · exact ⟨Nat.lt_trans h0 htL, Nat.lt_trans h1 htL⟩
                        refine wp_load_nr_a0 hdag hmDL (nid := tid.toNat)
                          (by rw [hnbEq]; exact htL) rfl ?_
                        refine wp_scale_const hScaleC hctx hmDL hstIn0 hstCert
                          (by dsimp only [Arg.val]; rw [hfNr.1]; exact hchLt.1)
                          (by dsimp only [Arg.val]; exact hasLe) fun n0 hn0Ok => ?_
                        c0fg; refine lfk_join2_mem
                          (LfkMulChildPost d in0 cert tid.toNat nr nvS sc)
                          (fun nenc child hy => ?_) (fun _ hJm => ?_)
                        · rcases hy with ⟨isC1, hC⟩
                          c0fg; refine wp_st_u64 sB (2 * sp1.toNat) hsp1EvLt hmStkL
                            (stk_addr_even hsPE hsp1Mul16) fun mM1 hmM1 => ?_
                          dsimp only [Arg.val] at hmM1; c0fg
                          refine wp_st_u64 sB (2 * sp1.toNat + 1)
                            (by rw [List.length_set]; exact hsp1OddLt) hmM1
                            (stk_addr_odd hsPE hsp1OffOk) fun mM2 hmM2 => ?_
                          dsimp only [Arg.val] at hmM2; rw [hC.2.1] at hmM2
                          c0fg; apply hJs4; rw [hsp1_1]
                          exact lstate_mul isC1 hctx htL hnr har2 rfl hopMul hchLt hC.1 hC.2.2
                            hsp1Lt haL hsL (by fperm hmM2) haccB hstkK1 hpop
                        · c0_hsplit_nobound
                          · have hn0 := hn0Ok hc
                            c0fg; refine wp_load_nr_a1 hdag hmDL (nid := tid.toNat)
                              (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                            c0fg; have hn0V := hn0.2.2.2; dsimp only [Arg.val] at hn0V
                            rw [hfNr.1, UInt32.toNat_toBitVec] at hn0V
                            exact hJm _ _ ⟨false, hn0.2.2.1, rfl, hn0V⟩
                          · c0fg; refine wp_load_nr_a1 hdag hmDL (nid := tid.toNat)
                              (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                            refine wp_scale_const hScaleC hctx hmDL hstIn0 hstCert
                              (by dsimp only [Arg.val]; rw [hfNr.2.1]; exact hchLt.2)
                              (by dsimp only [Arg.val]; exact hasLe) fun n1 hn1Ok => ?_
                            frecipe cclfk_ret0 hret0_L hn1B
                            have hn1 := hn1Ok (and1_ne0 hn1B)
                            refine wp_load_nr_a0 hdag hmDL (nid := tid.toNat)
                              (by rw [hnbEq]; exact htL) rfl ?_
                            c0fg; have hn1V := hn1.2.2.2; dsimp only [Arg.val] at hn1V
                            rw [hfNr.2.1, UInt32.toNat_toBitVec] at hn1V
                            exact hJm _ _ ⟨true, hn1.2.2.1, rfl, hn1V⟩
                      · frecipe step_lin_accum_bin hJe4 hJs4 true hnegSc
                          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
                    · frecipe cclfk_ret0_r (hJe3 () trivial) har3B
                      frecipe cclfk_ret0_r (hJe3 () trivial) hopPB
                      c0fg; refine wp_load_nr_a1 hdag hmDL (nid := tid.toNat)
                        (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                      frecipe cclfk_ret0 hret0_L hspPB
                      have harP : nr.ar = .pooled :=
                        (arity_of_op_ar hfNr.2.2.2 (beq_iff_eq.mpr har3B) (by decide)).2.2 rfl
                      have hopPAdd := norm_op_cases hfNr.2.2.1 hnorm (beq_iff_eq.mpr hopPB) rfl
                        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                      have hbP := hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harP
                      rcases hbP.2 with ⟨hbad, _⟩ | ⟨_, ha1Ge2, hpoolChLt⟩
                      · rcases hopPAdd with ⟨_, ho⟩ | ⟨_, _, ho⟩ <;>
                          rw [ho] at hbad <;> exact absurd hbad (by decide)
                      have hspPLe : sp1.toNat + nr.a1.toNat ≤ sCp :=
                        lfk_sp_sub1_add_le hspPos hspLe hsCpLt60 nr.a1.toNat_lt
                          (by rw [hcVE, hfNr.2.1, UInt32.toNat_toBitVec] at hspPB; exact hspPB)
                      refine wp_pool_base hPoolBase
                        (by dsimp only [Arg.val]; rwa [hstIn0, hstCert])
                        (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; exact hmDL) ?_
                      exact wp_ploop hRd32 hctx htL hnr hnbEq rfl
                        (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; rfl) hsPE hsBF
                        harP ha1Ge2 hbP.1 hpoolChLt hspPLe haL hsL hmL haccB hstkK1 hpop
                        ⟨fun has0 => hopPAdd.elim (fun h => h.2) (fun h => absurd has0 h.1),
                         fun _ => hopPAdd.elim Or.inl (fun h => Or.inr h.2)⟩ hJs3
                  · frecipe step_lin_accum_bin hJe2 hJs2 false rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                · frecipe cclfk_ret0_r (hJe1 () trivial) har1B
                  frecipe cclfk_ret0_r (hJe1 () trivial) hopNB
                  frecipe cclfk_ret0 hret0_L hsp1LtB
                  have har1 : nr.ar = .inline1 :=
                    (arity_of_op_ar hfNr.2.2.2 (beq_iff_eq.mpr har1B) (by decide)).1 rfl
                  have hopNeg := norm_op_cases hfNr.2.2.1 hnorm (beq_iff_eq.mpr hopNB) rfl
                    (Or.inl ⟨rfl, rfl, rfl⟩)
                  have hsp1Lt : sp1.toNat < sCp := by
                    rw [hcVE] at hsp1LtB; exact Nat.lt_of_not_ge hsp1LtB
                  refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                    hsp1OddLt hsp1OffOk hmDL hmStkL fun addr1 mN1 haddr1 hmN1 => ?_
                  c0fg; refine wp_st_u64 sB (2 * sp1.toNat + 1)
                    (by rw [List.length_set]; exact hsp1OddLt) hmN1 haddr1 fun mN2 hmN2 => ?_
                  dsimp only [Arg.val] at hmN2; c0fg; apply hJs1; rw [hsp1_1]
                  exact lstate_unary false hctx htL hnr har1 hsp1Lt haL hsL (by fperm hmN2)
                    haccB hstkK1 hpop ⟨hnegSc, hopNeg⟩
              · frecipe step_lin_accum_norm_op
            · frecipe cclfk_ret0_r (hJtrF () trivial) hasNeB
              frecipe cclfk_ret0_r (hJtrF () trivial) har1B
              frecipe cclfk_ret0_r (hJtrF () trivial) hopTRB
              frecipe cclfk_ret0 hret0_L hsp1LtB
              have hasNe : aS ≠ 0 := fun hz => hasNeB (BitVec.eq_of_toNat_eq hz)
              have har1 : nr.ar = .inline1 :=
                (arity_of_op_ar hfNr.2.2.2 (beq_iff_eq.mpr har1B) (by decide)).1 rfl
              have hopTR : nr.op = NodeOp.toReal.toUInt16 := by
                have h1 := congrArg BitVec.toNat hopTRB
                change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat = _ at h1
                rw [hfNr.2.2.1] at h1; exact UInt16.toNat_inj.mp h1
              have hsp1Lt : sp1.toNat < sCp := by
                rw [hcVE] at hsp1LtB; exact Nat.lt_of_not_ge hsp1LtB
              refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                hsp1OddLt hsp1OffOk hmDL hmStkL fun addr1 mT1 haddr1 hmT1 => ?_
              refine wp_st_u64 sB (2 * sp1.toNat + 1)
                (by rw [List.length_set]; exact hsp1OddLt) hmT1 haddr1 fun mT2 hmT2 => ?_
              dsimp only [Arg.val] at hmT2; c0fg; apply hJs; rw [hsp1_1]
              exact lstate_unary true hctx htL hnr har1 hsp1Lt haL hsL (by fperm hmT2) haccB
                hstkK1 hpop ⟨hasNe, hopTR, rfl⟩
        · rcases hmvCase with hL | hR
          · exact absurd hL.1 hc
          · c0fg; exact hJc sp1 mlV hR.2
      · rw [← hkLinVloop]; have hsp1LeCap : sp1.toNat ≤ sCp := Nat.le_of_lt hsp1LtCap
        have hpS8Lt : pS.toNat + 8 * nVars < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ rB) (hscrEnd.symm ▸ hwFit)
        c0_hsplit_nobound
        · rcases hFastInfo hc with ⟨htCap, htWs, hF⟩
          exact wp_vloop_fast hAux32 hnvPos rfl hnvLe hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1
            haL hsL hsp1LeCap hcertFit hvmPtr hvmBnd rfl hpS8Lt hscLo hscHi (hF.1 ▸ hmL)
            haccB hstkK1 hpop hret0_L
            (fun mv mlV h => hJm mv mlV (by dsimp only [S]; rw [hF.1]; exact h))
        · have hS := hSlowInfo hc
          exact wp_vloop_slow hAux32 hnvPos rfl haL hsL hsp1LeCap hcertFit hvmPtr hvmBnd rfl
            hpS8Lt hscLo hscHi (hS.1 ▸ hmL) haccB hstkK1 hpop hret0_L
            (fun mv mlV h => hJm mv mlV (by dsimp only [S]; rw [hS.1]; exact h))
  · c0_hsplit_nobound
    · rcases hFastInfo hc with ⟨htCap, htWs, hF⟩
      rcases hF.2.2.2.2.2.2 with ⟨nd0, ovf0, dirty0, hmHdr⟩
      c0fg; refine wp_ld_u64 fscr 2 (by simp) hmHdr (by dsimp only [Arg.val]; rfl) ?_
      c0fg; refine wp_ld_u64 fscr 3 (by simp) hmHdr (by dsimp only [Arg.val]; rfl) ?_
      c0fg; rw [hF.2.2.2.2.2.1, hF.2.2.2.2.1] at hJfm; exact hJfm
    · have hS := hSlowInfo hc; c0fg; rw [hS.2.1, hS.2.2] at hJfm; exact hJfm
#assert_std3 cpc_lin_accum_expr_wp

private def LfkAtomTightPost (h : Linarith.LinHyp) (isIntAtom : Bool) (relBv tightBv : Val i32) :
    Prop :=
  (tightBv = 0#32 ∨ tightBv = 1#32) ∧ (tightBv.toNat = 0 ∨ (tightBv.toNat = 1 ∧ isIntAtom = true)) ∧
  ((h.kind = .le ∧ ((relBv.toNat = 1 ∧ tightBv.toNat = 1) ∨
      ((relBv.toNat = 0 ∨ relBv.toNat = 1 ∨ relBv.toNat = 2) ∧ tightBv.toNat = 0))) ∨
   (h.kind = .lt ∧ relBv.toNat = 1 ∧ tightBv.toNat = 0) ∨
   (h.kind = .eq ∧ relBv.toNat = 2 ∧ tightBv.toNat = 0))
private def LfkAtomRelPost (d : DagView) (nr : NodeRec) (isIntAtom effNeg : Bool)
    (relBv aBv bBv : Val i32) : Prop :=
  (UInt32.ofBitVec aBv = nr.a0 ∨ UInt32.ofBitVec aBv = nr.a1) ∧
  (UInt32.ofBitVec bBv = nr.a0 ∨ UInt32.ofBitVec bBv = nr.a1) ∧
  d.nodeSortExt nr.a1.toNat = (if isIntAtom then .int else .real) ∧
  let opLe := if isIntAtom then NodeOp.intLe.toUInt16 else NodeOp.realLe.toUInt16
  let opLt := if isIntAtom then NodeOp.intLt.toUInt16 else NodeOp.realLt.toUInt16
  let opGe := if isIntAtom then NodeOp.intGe.toUInt16 else NodeOp.realGe.toUInt16
  let opGt := if isIntAtom then NodeOp.intGt.toUInt16 else NodeOp.realGt.toUInt16
  (nr.op = opLe ∧ ((effNeg = false ∧ relBv.toNat = 0 ∧ UInt32.ofBitVec aBv = nr.a0 ∧
      UInt32.ofBitVec bBv = nr.a1) ∨ (effNeg = true ∧ relBv.toNat = 1 ∧
      UInt32.ofBitVec aBv = nr.a1 ∧ UInt32.ofBitVec bBv = nr.a0))) ∨
  (nr.op = opLt ∧ ((effNeg = false ∧ relBv.toNat = 1 ∧ UInt32.ofBitVec aBv = nr.a0 ∧
      UInt32.ofBitVec bBv = nr.a1) ∨ (effNeg = true ∧ relBv.toNat = 0 ∧
      UInt32.ofBitVec aBv = nr.a1 ∧ UInt32.ofBitVec bBv = nr.a0))) ∨
  (nr.op = opGe ∧ ((effNeg = false ∧ relBv.toNat = 0 ∧ UInt32.ofBitVec aBv = nr.a1 ∧
      UInt32.ofBitVec bBv = nr.a0) ∨ (effNeg = true ∧ relBv.toNat = 1 ∧
      UInt32.ofBitVec aBv = nr.a0 ∧ UInt32.ofBitVec bBv = nr.a1))) ∨
  (nr.op = opGt ∧ ((effNeg = false ∧ relBv.toNat = 1 ∧ UInt32.ofBitVec aBv = nr.a1 ∧
      UInt32.ofBitVec bBv = nr.a0) ∨ (effNeg = true ∧ relBv.toNat = 0 ∧
      UInt32.ofBitVec aBv = nr.a0 ∧ UInt32.ofBitVec bBv = nr.a1))) ∨
  (nr.op = NodeOp.eq.toUInt16 ∧ effNeg = false ∧ relBv.toNat = 2 ∧
    UInt32.ofBitVec aBv = nr.a0 ∧ UInt32.ofBitVec bBv = nr.a1)
local fc_recipe! step_match_lfk_tight := "
  have hkindNat : (auxRd64 hypBs 0 &&& (255 : Val i64)).toNat =
      (auxRd64 hypBs 0).toNat % 256 := by
    change (auxRd64 hypBs 0 &&& 0xFF#64).toNat = _
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  c0_hsplit_nobound
  · have hkLe : (h).kind = .le := by
      have h0 : (auxRd64 hypBs 0).toNat % 256 = 0 := by
        rw [← hkindNat]; exact congrArg BitVec.toNat hc
      rw [h0] at hkDec; exact (Option.some.inj hkDec).symm
    refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJtight xs.1 h') fun _ hJt0 => ?_
    c0_hsplit_nobound
    · have hr1 : (relBv).toNat = 1 := congrArg BitVec.toNat hc
      refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJt0 xs h') fun _ hJt1 => ?_
      c0_hsplit_nobound
      · c0fg; have hii1 : isIntAtom = true := beq_iff_eq.mpr hc
        exact hJt1 (1#32, ()) ⟨Or.inr rfl, Or.inr ⟨rfl, hii1⟩, Or.inl ⟨hkLe, Or.inl ⟨hr1, rfl⟩⟩⟩
      · c0fg; exact hJt1 (0#32, ()) ⟨Or.inl rfl, Or.inl rfl,
          Or.inl ⟨hkLe, Or.inr ⟨Or.inr (Or.inl hr1), rfl⟩⟩⟩
    · c0_hsplit_nobound
      · frecipe cclfk_ret0 hret0_m hr2B
        c0fg; have hr2 : (relBv).toNat = 2 := congrArg BitVec.toNat hr2B
        exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl rfl,
          Or.inl ⟨hkLe, Or.inr ⟨Or.inr (Or.inr hr2), rfl⟩⟩⟩
      · c0fg; have hr0 : (relBv).toNat = 0 := congrArg BitVec.toNat hc
        exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl rfl,
          Or.inl ⟨hkLe, Or.inr ⟨Or.inl hr0, rfl⟩⟩⟩
  · refine wp_join_grp_mem
      (fun _ => ((h).kind = .lt ∧ (relBv).toNat = 1) ∨ ((h).kind = .eq ∧ (relBv).toNat = 2))
      (fun _ h' => by
        fsteps_straight
        exact hJtight 0#32 ⟨Or.inl rfl, Or.inl rfl, h'.elim
          (fun h1 => Or.inr (Or.inl ⟨h1.1, h1.2, rfl⟩))
          (fun h1 => Or.inr (Or.inr ⟨h1.1, h1.2, rfl⟩))⟩)
      fun _ hJt2 => ?_
    c0_hsplit_nobound
    · have hkLt : (h).kind = .lt := by
        have h1 : (auxRd64 hypBs 0).toNat % 256 = 1 := by
          rw [← hkindNat]; exact congrArg BitVec.toNat hc
        rw [h1] at hkDec; exact (Option.some.inj hkDec).symm
      frecipe cclfk_ret0 hret0_m hr1B
      c0fg; exact hJt2 () (Or.inl ⟨hkLt, congrArg BitVec.toNat hr1B⟩)
    · frecipe cclfk_ret0_r hret0_m hk2B
      have hkEq : (h).kind = .eq := by
        have h2 : (auxRd64 hypBs 0).toNat % 256 = 2 := by
          rw [← hkindNat]; exact congrArg BitVec.toNat hk2B
        rw [h2] at hkDec; exact (Option.some.inj hkDec).symm
      frecipe cclfk_ret0 hret0_m hr2B
      c0fg; exact hJt2 () (Or.inr ⟨hkEq, congrArg BitVec.toNat hr2B⟩)"
local fc_recipe! step_match_lfk_rel := "
  have huA0 : UInt32.ofBitVec (rawNodeRec in0 cert (curBv).toNat).a0 = (nr).a0 := by
    rw [ha0RawEq, UInt32.ofBitVec_toBitVec]
  have huA1 : UInt32.ofBitVec (rawNodeRec in0 cert (curBv).toNat).a1 = (nr).a1 := by
    rw [ha1RawEq, UInt32.ofBitVec_toBitVec]
  c0_hsplit_nobound
  · have hcr := cmp_op_and_rhs_sort hctx hcurLt hnr har2 ha0S hopRaw
      (opI := .intLe) (opR := .realLe) rfl rfl (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (beq_iff_eq.mpr hc)
    refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJrel xs.1 xs.2.1 xs.2.2.1 h')
      fun _ hJb => ?_
    c0_hsplit_nobound
    · c0fg; exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hcr.2,
        Or.inl ⟨hcr.1, Or.inl ⟨lfk_eff_neg_false hc, rfl, huA0, huA1⟩⟩⟩
    · c0fg; exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hcr.2,
        Or.inl ⟨hcr.1, Or.inr ⟨lfk_eff_neg_true hneg01 hc, rfl, huA1, huA0⟩⟩⟩
  · refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJrel xs.1 xs.2.1 xs.2.2.1 h')
      fun _ hJr1 => ?_
    c0_hsplit_nobound
    · have hcr := cmp_op_and_rhs_sort hctx hcurLt hnr har2 ha0S hopRaw
        (opI := .intLt) (opR := .realLt) rfl rfl (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (beq_iff_eq.mpr hc)
      refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJr1 xs h') fun _ hJb => ?_
      c0_hsplit_nobound
      · c0fg; exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hcr.2,
          Or.inr (Or.inl ⟨hcr.1, Or.inl ⟨lfk_eff_neg_false hc, rfl, huA0, huA1⟩⟩)⟩
      · c0fg; exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hcr.2,
          Or.inr (Or.inl ⟨hcr.1, Or.inr ⟨lfk_eff_neg_true hneg01 hc, rfl, huA1, huA0⟩⟩)⟩
    · refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJr1 xs h') fun _ hJr2 => ?_
      c0_hsplit_nobound
      · have hcr := cmp_op_and_rhs_sort hctx hcurLt hnr har2 ha0S hopRaw
          (opI := .intGe) (opR := .realGe) rfl rfl (Or.inr (Or.inr (Or.inl rfl)))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (beq_iff_eq.mpr hc)
        refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJr2 xs h') fun _ hJb => ?_
        c0_hsplit_nobound
        · c0fg; exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hcr.2,
            Or.inr (Or.inr (Or.inl ⟨hcr.1, Or.inl ⟨lfk_eff_neg_false hc, rfl, huA1, huA0⟩⟩))⟩
        · c0fg; exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hcr.2,
            Or.inr (Or.inr (Or.inl ⟨hcr.1, Or.inr ⟨lfk_eff_neg_true hneg01 hc, rfl, huA0, huA1⟩⟩))⟩
      · refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJr2 xs h') fun _ hJr3 => ?_
        c0_hsplit_nobound
        · have hcr := cmp_op_and_rhs_sort hctx hcurLt hnr har2 ha0S hopRaw
            (opI := .intGt) (opR := .realGt) rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
            (beq_iff_eq.mpr hc)
          refine wp_fwd_grp_P (fun xs h' => by fsteps_straight; exact hJr3 xs h') fun _ hJb => ?_
          c0_hsplit_nobound
          · c0fg; exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, hcr.2,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨hcr.1,
                Or.inl ⟨lfk_eff_neg_false hc, rfl, huA1, huA0⟩⟩)))⟩
          · c0fg; exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, hcr.2,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨hcr.1,
                Or.inr ⟨lfk_eff_neg_true hneg01 hc, rfl, huA0, huA1⟩⟩)))⟩
        · frecipe cclfk_ret0_r hret0_m hopEqB; frecipe cclfk_ret0_r hret0_m hn0B
          have ho : (nr).op = NodeOp.eq.toUInt16 := by
            have h1 := congrArg BitVec.toNat hopEqB; rw [(hopRaw)] at h1
            exact UInt16.toNat_inj.mp h1
          have ha1S : (d).nodeSortExt (nr).a1.toNat = if isIntAtom then .int else .real := by
            rw [cmp_rhs_sort_of_rawDagCtx hctx hcurLt hnr har2 ho
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))), (ha0S)]
          c0fg; exact hJr3 (2#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, ha1S,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨ho, lfk_eff_neg_false hn0B, rfl, huA0, huA1⟩)))⟩"

private def LfkCleanDirtyState (accB okIn : Val i64) (nv : Nat) (dirty : List (BitVec 32))
    (accIn : List (BitVec 64)) (Frest : Mem 64 → Prop) (diN : Nat) (okL : BitVec 64)
    (ml : Mem 64) : Prop :=
  (okL = 0#64 ∨ okL = 1#64) ∧ ∃ accL : List (BitVec 64), accL.length = nv ∧
    (array (t := i64) accB accL ⋆ Frest) ml ∧ accL.getD 0 0#64 = 0#64 ∧
    (∀ i < diN, (dirty.getD i 0#32).toNat < nv → accL.getD (dirty.getD i 0#32).toNat 0#64 = 0#64) ∧
    (∀ v < nv, accL.getD v 0#64 = 0#64 ∨ accL.getD v 0#64 = accIn.getD v 0#64) ∧
    (okL = 1#64 → okIn = 1#64 ∧ ∀ v < nv, accL.getD v 0#64 = accIn.getD v 0#64)
private def LfkCleanFullState (accB okIn : Val i64) (nv : Nat) (accIn : List (BitVec 64))
    (Frest : Mem 64 → Prop) (vN : Nat) (okL : BitVec 64) (ml : Mem 64) : Prop :=
  (okL = 0#64 ∨ okL = 1#64) ∧ ∃ accL : List (BitVec 64), accL.length = nv ∧
    (array (t := i64) accB accL ⋆ Frest) ml ∧ (∀ i < vN, accL.getD i 0#64 = 0#64) ∧
    (∀ i < nv, vN ≤ i → accL.getD i 0#64 = accIn.getD i 0#64) ∧
    (okL = 1#64 → okIn = 1#64 ∧ ∀ i < vN, accIn.getD i 0#64 = 0#64)
private theorem wp_match_lfk_fast_cleanup {Γ : Env} {Q : Post [i64]} {X : XPost} {mIn : Mem 64}
    {fscr accB nvBv okIn : Val i64} {htCap nd ovf remB : Nat}
    {dirty htWs : List (BitVec 32)} {accIn : List (BitVec 64)} {R_fr : Mem 64 → Prop}
    {h1 h2 h3 h4 h5 h6 h7 : _}
    (hnvPos : 0 < nvBv.toNat) (hnvLe : nvBv.toNat ≤ 0x04000001)
    (hndLe : nd ≤ 256) (hovfLe : ovf ≤ 1) (hdL : dirty.length = 256)
    (haInL : accIn.length = nvBv.toNat)
    (haccB : accB = fscr + BitVec.ofNat 64 (1056 + 4 * htCap))
    (hokIn01 : okIn = 0#64 ∨ okIn = 1#64) (hcov : LfkDirtyCovers accIn dirty nd ovf)
    (hmIn : (array (t := i64) fscr [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
        BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
      array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
      array (t := i64) accB accIn ⋆
      region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr) mIn)
    (hOut : ∀ (okOut : BitVec 64) (mOut : Mem 64), (okOut = 0#64 ∨ okOut = 1#64) →
      (LfkFastReady fscr nvBv.toNat htCap remB htWs ⋆ R_fr) mOut →
      (okOut = 1#64 → okIn = 1#64 ∧ ∀ i < nvBv.toNat, accIn.getD i 0#64 = 0#64) →
      Q (okOut, ()) mOut) :
    wp Γ Q X
      (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun z0 =>
       .let_ (Op.mk (.mul i64) (.var z0.1, .imm 8, ())) fun o0 =>
       .let_ (Op.mk (.add i64) (.var fscr, .var o0.1, ())) fun p0 => .load i64 (.var p0.1) fun nd =>
       .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun z1 =>
       .let_ (Op.mk (.mul i64) (.var z1.1, .imm 8, ())) fun o1 =>
       .let_ (Op.mk (.add i64) (.var fscr, .var o1.1, ())) fun p1 => .load i64 (.var p1.1) fun ov =>
       .group (sig := [[i64]]) (fun _ => .cons (fun q0 => .group (sig := [[i64]])
         (fun _ => .cons (fun q1 =>
           .let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun s0 =>
           .let_ (Op.mk (.mul i64) (.var s0.1, .imm 8, ())) fun so0 =>
           .let_ (Op.mk (.add i64) (.var fscr, .var so0.1, ())) fun sp0 =>
           .store (.imm (t := i64) 0) (.var sp0.1)
             (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
              .let_ (Op.mk (.mul i64) (.var s1.1, .imm 8, ())) fun so1 =>
              .let_ (Op.mk (.add i64) (.var fscr, .var so1.1, ())) fun sp1 =>
              .store (.imm (t := i64) 0) (.var sp1.1) (.ret (.var q1.1, ())))) .nil) fun Jcl =>
         .let_ (Op.mk (.cmp .eq i64 .bool h1) (.var ov, .imm 0, ())) fun covf =>
         .jnz (.var covf.1) (.let_ (Op.mk (.add i64) (.var fscr, .imm 32, ())) fun dBase =>
           .group (sig := [[i64, i64]]) (fun Jd => .cons (fun qd =>
             .let_ (Op.mk (.cmp .ult i64 .bool h2) (.var qd.2.1, .var nd, ())) fun cdi =>
             .jnz (.var cdi.1)
               (.let_ (Op.mk (.mul i64) (.var qd.2.1, .imm 4, ())) fun doff =>
                .let_ (Op.mk (.add i64) (.var dBase.1, .var doff.1, ())) fun dptr =>
                .load i32 (.var dptr.1) fun dv32 =>
                .let_ (Op.mk (.zext 32 64) (.var dv32, ())) fun dv => .group (sig := [[i64]])
                  (fun _ => .cons (fun qn =>
                    .let_ (Op.mk (.add i64) (.var qd.2.1, .imm 1, ())) fun di1 =>
                    .jump Jd.1 (.var qn.1, .var di1.1, ())) .nil) fun Jdi =>
                  .let_ (Op.mk (.cmp .ult i64 .bool h3) (.var dv.1, .var nvBv, ())) fun cdv =>
                  .jnz (.var cdv.1) (.let_ (Op.mk (.mul i64) (.var dv.1, .imm 8, ())) fun ao =>
                    .let_ (Op.mk (.add i64) (.var accB, .var ao.1, ())) fun ap =>
                    .load i64 (.var ap.1) fun av =>
                    .let_ (Op.mk (.cmp .ne i64 .bool h4) (.var av, .imm 0, ())) fun cav =>
                    .jnz (.var cav.1) (.let_ (Op.mk (.mul i64) (.var dv.1, .imm 8, ())) fun ao2 =>
                      .let_ (Op.mk (.add i64) (.var accB, .var ao2.1, ())) fun ap2 =>
                      .store (.imm (t := i64) 0) (.var ap2.1) (.jump Jdi.1 (.imm 0, ())))
                      (.jump Jdi.1 (.var qd.1, ()))) (.jump Jdi.1 (.var qd.1, ())))
               (.jump Jcl.1 (.var qd.1, ()))) .nil) (fun Jd => .jump Jd.1 (.var q0.1, .imm 0, ())))
           (.group (sig := [[i64, i64]]) (fun Jv => .cons (fun qv =>
             .let_ (Op.mk (.cmp .ult i64 .bool h5) (.var qv.2.1, .var nvBv, ())) fun cv =>
             .jnz (.var cv.1) (.group (sig := [[i64]]) (fun _ => .cons (fun qn =>
               .let_ (Op.mk (.add i64) (.var qv.2.1, .imm 1, ())) fun v1 =>
               .jump Jv.1 (.var qn.1, .var v1.1, ())) .nil) fun Jvs =>
               .let_ (Op.mk (.mul i64) (.var qv.2.1, .imm 8, ())) fun ao =>
               .let_ (Op.mk (.add i64) (.var accB, .var ao.1, ())) fun ap =>
               .load i64 (.var ap.1) fun av =>
               .let_ (Op.mk (.cmp .ne i64 .bool h6) (.var av, .imm 0, ())) fun cav =>
               .jnz (.var cav.1) (.let_ (Op.mk (.mul i64) (.var qv.2.1, .imm 8, ())) fun ao2 =>
                 .let_ (Op.mk (.add i64) (.var accB, .var ao2.1, ())) fun ap2 =>
                 .store (.imm (t := i64) 0) (.var ap2.1) (.jump Jvs.1 (.imm 0, ())))
                 (.jump Jvs.1 (.var qv.1, ()))) (.jump Jcl.1 (.var qv.1, ()))) .nil)
             (fun Jv => .jump Jv.1 (.var q0.1, .imm 1, ())))) .nil) fun J0 =>
         .let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun a0z =>
         .let_ (Op.mk (.mul i64) (.var a0z.1, .imm 8, ())) fun a0o =>
         .let_ (Op.mk (.add i64) (.var accB, .var a0o.1, ())) fun a0p =>
         .load i64 (.var a0p.1) fun av0 =>
         .let_ (Op.mk (.cmp .ne i64 .bool h7) (.var av0, .imm 0, ())) fun ca0 =>
         .jnz (.var ca0.1) (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun a0z2 =>
           .let_ (Op.mk (.mul i64) (.var a0z2.1, .imm 8, ())) fun a0o2 =>
           .let_ (Op.mk (.add i64) (.var accB, .var a0o2.1, ())) fun a0p2 =>
           .store (.imm (t := i64) 0) (.var a0p2.1) (.jump J0.1 (.imm 0, ())))
           (.jump J0.1 (.var okIn, ()))) mIn := by
  let accOff := 1056 + 4 * htCap
  let hdr0 : List (BitVec 64) :=
    [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf, BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 accOff]
  let Frest : Mem 64 → Prop := array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 32#64) dirty ⋆
    array (t := i32) (fscr + 1056#64) htWs ⋆
    region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr
  have hndNat : (BitVec.ofNat 64 nd).toNat = nd :=
    cpc_bv64_ofNat_lt (Nat.lt_of_le_of_lt hndLe (by decide))
  have hnv8Lt64 : 8 * nvBv.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnvLe) (by decide)
  have hnvLt64 : nvBv.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hnvLe (by decide)
  have hmFh0 : (array (t := i64) fscr hdr0 ⋆ (array (t := i32) (fscr + 32#64) dirty ⋆
      array (t := i32) (fscr + 1056#64) htWs ⋆ array (t := i64) accB accIn ⋆
      region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr)) mIn := by fperm hmIn
  have hmAcc0 : (array (t := i64) accB accIn ⋆ Frest) mIn := by fperm hmIn
  c0fg; refine wp_load_acc64 fscr 0 (by simp [hdr0]) hmFh0 (by dsimp only [Arg.val]; simp) ?_
  c0fg; refine wp_load_acc64 fscr 1 (by simp [hdr0]) hmFh0 (by dsimp only [Arg.val]; rfl) ?_
  refine lfk_join1_ex (fun ok1 (acc1 : List (BitVec 64)) m1 => (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      acc1.length = nvBv.toNat ∧ (array (t := i64) accB acc1 ⋆ Frest) m1 ∧
      acc1.getD 0 0#64 = 0#64 ∧ (∀ v < nvBv.toNat, 1 ≤ v → acc1.getD v 0#64 = accIn.getD v 0#64) ∧
      (ok1 = 1#64 → okIn = 1#64 ∧ accIn.getD 0 0#64 = 0#64))
    (fun ok1 acc1 m1 hx => ?_) (fun _ hJ0 => ?_)
  · have hok1_01 := hx.1; have ha1L := hx.2.1; have hm1 := hx.2.2.1
    have hz1_0 := hx.2.2.2.1; have hrest1 := hx.2.2.2.2.1; have hok1 := hx.2.2.2.2.2
    refine lfk_join1_ex (fun ok2 (acc2 : List (BitVec 64)) m2 => (ok2 = 0#64 ∨ ok2 = 1#64) ∧
        acc2.length = nvBv.toNat ∧ (array (t := i64) accB acc2 ⋆ Frest) m2 ∧
        (∀ v < nvBv.toNat, acc2.getD v 0#64 = 0#64) ∧
        (ok2 = 1#64 → okIn = 1#64 ∧ ∀ v < nvBv.toNat, accIn.getD v 0#64 = 0#64))
      (fun ok2 acc2 m2 hy => ?_) (fun _ hJcl => ?_)
    · have hok2_01 := hy.1; have ha2L := hy.2.1; have hm2 := hy.2.2.1
      have hz2All := hy.2.2.2.1; have hok2 := hy.2.2.2.2
      have hmFh2 : (array (t := i64) fscr hdr0 ⋆ (array (t := i32) (fscr + 32#64) dirty ⋆
          array (t := i32) (fscr + 1056#64) htWs ⋆ array (t := i64) accB acc2 ⋆
          region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr)) m2 := by fperm hm2
      c0fg; refine wp_store_acc64 fscr 0 (by simp [hdr0]) hmFh2 (by dsimp only [Arg.val]; simp)
        fun m3 hm3 => ?_; dsimp only [Arg.val] at hm3; c0fg
      refine wp_store_acc64 fscr 1 (by simp [hdr0]) hm3 (by dsimp only [Arg.val]; rfl)
        fun m4 hm4 => ?_; dsimp only [Arg.val] at hm4; fsteps_straight
      have hregP : accB + BitVec.ofNat 64 (8 * nvBv.toNat) =
          fscr + BitVec.ofNat 64 (accOff + 8 * nvBv.toNat) := by
        rw [haccB]; exact ptr_add_ofNat_assoc ..
      have hset01 : (hdr0.set 0 (0 : Val i64)).set 1 (0 : Val i64) =
          [BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 (htCap - 1),
           BitVec.ofNat 64 accOff] := rfl
      rw [hset01, hregP] at hm4
      have hmR : (LfkFastScrAt fscr nvBv.toNat htCap 0 0 remB dirty htWs acc2 ⋆ R_fr) m4 := by
        unfold LfkFastScrAt; dsimp only; rw [← haccB]; fperm hm4
      exact hOut ok2 m4 hok2_01 (sep_lfast_ready_intro hdL ha2L hz2All hmR) hok2
    · c0_hsplit_nobound
      · have hovf0 : ovf = 0 := by
          have h1 := congrArg BitVec.toNat hc; change (BitVec.ofNat 64 ovf).toNat = 0 at h1
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hovfLe (by decide))] at h1
        have hcov0 : LfkDirtyCovers accIn dirty nd 0 := hovf0 ▸ hcov
        c0fg; refine lfk_loop2 (fun okL di ml => di.toNat ≤ nd ∧
            LfkCleanDirtyState accB okIn nvBv.toNat dirty accIn Frest di.toNat okL ml)
          (fun _ di => nd - di.toNat) (fun _ hJd0 => by
            c0fg; refine hJd0 ok1 0#64 m1 ⟨Nat.zero_le _, hok1_01, acc1, ha1L, hm1, hz1_0,
              fun _ hi => absurd hi (Nat.not_lt_zero _), fun v hv => ?_, fun h1 => ?_⟩
            · by_cases hv0 : v = 0
              · subst hv0; exact Or.inl hz1_0
              · exact Or.inr (hrest1 v hv (Nat.pos_of_ne_zero hv0))
            · refine ⟨(hok1 h1).1, fun v hv => ?_⟩
              by_cases hv0 : v = 0
              · subst hv0; rw [hz1_0, (hok1 h1).2]
              · exact hrest1 v hv (Nat.pos_of_ne_zero hv0))
          (fun _ okL di ml hz ihD => ?_)
        dsimp only [LfkCleanDirtyState] at hz
        have hdiLe := hz.1; have hokL01 := hz.2.1; rcases hz.2.2 with ⟨accL, hA⟩
        have haLL := hA.1; have hmL := hA.2.1; have hzL0 := hA.2.2.1
        have hdzL := hA.2.2.2.1; have hsubL := hA.2.2.2.2.1; have hokL := hA.2.2.2.2.2
        c0_hsplit_nobound
        · have hdiLt : di.toNat < nd := by
            change di.toNat < (BitVec.ofNat 64 nd).toNat at hc; rwa [hndNat] at hc
          have hdiLt256 : di.toNat < 256 := Nat.lt_of_lt_of_le hdiLt hndLe
          have hmDirtyL : (array (t := i32) (fscr + 32#64) dirty ⋆
              (array (t := i64) accB accL ⋆ array (t := i64) fscr hdr0 ⋆
               array (t := i32) (fscr + 1056#64) htWs ⋆
               region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr)) ml := by fperm hmL
          c0fg; refine wp_load_u32_m2 (fscr + 32#64) di.toNat (hdL.symm ▸ hdiLt256) hmDirtyL
            (by dsimp only [Arg.val]; rw [cpc_bv64_mul4_eq_ofNat (Nat.lt_trans
                  (Nat.mul_lt_mul_of_pos_left hdiLt256 (by decide)) (by decide))]; rfl) ?_; c0fg
          let dvBv : BitVec 64 := BitVec.setWidth 64 (dirty.getD di.toNat 0#32)
          have hdvNat : dvBv.toNat = (dirty.getD di.toNat 0#32).toNat := by
            dsimp only [dvBv]; rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (Nat.lt_trans (dirty.getD di.toNat 0#32).isLt (by decide))
          have hdi1 : (di + (1 : Val i64)).toNat = di.toNat + 1 :=
            cpc_bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ hdiLt256) (by decide))
          refine lfk_join1 (LfkCleanDirtyState accB okIn nvBv.toNat dirty accIn Frest
              (di.toNat + 1)) (fun okN mN hw => by
              c0fg; exact ihD okN (di + (1 : Val i64)) mN (hdi1.symm ▸ lfk_sub_lt_succ hdiLt)
                ⟨hdi1.symm ▸ Nat.succ_le_of_lt hdiLt, by rw [hdi1]; exact hw⟩) (fun _ hJdi => ?_)
          c0_hsplit_nobound
          · have hdvLt : (dirty.getD di.toNat 0#32).toNat < nvBv.toNat := by
              rw [Nat.mod_eq_of_lt (Nat.lt_trans (dirty.getD di.toNat 0#32).isLt (by decide))] at hc
              exact hc
            have hdv8Lt64 : 8 * (dirty.getD di.toNat 0#32).toNat < 2 ^ 64 :=
              Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hdvLt (by decide)) hnv8Lt64
            c0fg; refine wp_load_acc64 accB (dirty.getD di.toNat 0#32).toNat (haLL.symm ▸ hdvLt) hmL
              (by dsimp only [Arg.val]
                  rw [cpc_bv64_mul8_eq_ofNat (hdvNat.symm ▸ hdv8Lt64), hdvNat]) ?_
            c0_hsplit_nobound
            · c0fg; refine wp_store_acc64 accB (dirty.getD di.toNat 0#32).toNat (haLL.symm ▸ hdvLt)
                hmL (by dsimp only [Arg.val]
                        rw [cpc_bv64_mul8_eq_ofNat (hdvNat.symm ▸ hdv8Lt64), hdvNat])
                fun mN hmN => ?_; dsimp only [Arg.val] at hmN; c0fg
              refine hJdi 0#64 mN ⟨Or.inl rfl, accL.set (dirty.getD di.toNat 0#32).toNat 0#64,
                by rw [List.length_set]; exact haLL, hmN, ?_, ?_, ?_, fun h => absurd h (by decide)⟩
              · by_cases h0 : (dirty.getD di.toNat 0#32).toNat = 0
                · rw [h0]; exact gd_eq_m2 _ _ _ _ (haLL.symm ▸ hnvPos)
                · rw [gd_ne_m2 _ _ _ _ _ h0]; exact hzL0
              · intro i hi hlt
                by_cases hie : (dirty.getD i 0#32).toNat = (dirty.getD di.toNat 0#32).toNat
                · rw [hie]; exact gd_eq_m2 _ _ _ _ (haLL.symm ▸ hdvLt)
                · have hil : i < di.toNat := by
                    by_cases he : i = di.toNat
                    · subst he; exact absurd rfl hie
                    · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) he
                  rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]; exact hdzL i hil hlt
              · intro v hv
                by_cases hve : v = (dirty.getD di.toNat 0#32).toNat
                · subst hve; exact Or.inl (gd_eq_m2 _ _ _ _ (haLL.symm ▸ hdvLt))
                · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hve)]; exact hsubL v hv
            · have hdv0 : accL.getD (dirty.getD di.toNat 0#32).toNat 0#64 = 0#64 := hc
              c0fg; refine hJdi okL ml ⟨hokL01, accL, haLL, hmL, hzL0, fun i hi hlt => ?_,
                hsubL, hokL⟩
              by_cases hil : i < di.toNat
              · exact hdzL i hil hlt
              · rw [lfk_eq_of_lt_succ hi hil]; exact hdv0
          · have hdvGe : nvBv.toNat ≤ (dirty.getD di.toNat 0#32).toNat := by
              rw [Nat.mod_eq_of_lt (Nat.lt_trans (dirty.getD di.toNat 0#32).isLt (by decide))] at hc
              exact Nat.le_of_not_lt hc
            c0fg; refine hJdi okL ml ⟨hokL01, accL, haLL, hmL, hzL0, fun i hi hlt => ?_,
              hsubL, hokL⟩
            by_cases hil : i < di.toNat
            · exact hdzL i hil hlt
            · rw [lfk_eq_of_lt_succ hi hil] at hlt; exact absurd hlt (Nat.not_lt.mpr hdvGe)
        · have hdiEq : di.toNat = nd := by
            change ¬di.toNat < (BitVec.ofNat 64 nd).toNat at hc; rw [hndNat] at hc
            exact Nat.le_antisymm hdiLe (Nat.le_of_not_lt hc)
          rw [hdiEq] at hdzL; have hd := fast_cleanup_dirty_done haInL hcov0 hzL0 hdzL hsubL hokL
          c0fg; exact hJcl okL accL ml ⟨hokL01, haLL, hmL, hd.1, hd.2⟩
      · refine lfk_loop2 (fun okL v ml => 1 ≤ v.toNat ∧ v.toNat ≤ nvBv.toNat ∧
            LfkCleanFullState accB okIn nvBv.toNat accIn Frest v.toNat okL ml)
          (fun _ v => nvBv.toNat - v.toNat) (fun _ hJv0 => by
            c0fg; refine hJv0 ok1 1#64 m1 ⟨Nat.le_refl 1, hnvPos, hok1_01, acc1, ha1L, hm1,
              fun i hi => by rw [Nat.lt_one_iff.mp hi]; exact hz1_0, hrest1,
              fun h1 => ⟨(hok1 h1).1, fun i hi => by rw [Nat.lt_one_iff.mp hi]; exact (hok1 h1).2⟩⟩)
          (fun _ okL v ml hz ihV => ?_)
        dsimp only [LfkCleanFullState] at hz
        have hv1Ge := hz.1; have hvLe := hz.2.1; have hokL01 := hz.2.2.1
        rcases hz.2.2.2 with ⟨accL, hA⟩
        have haLL := hA.1; have hmL := hA.2.1; have hzL := hA.2.2.1
        have hrestL := hA.2.2.2.1; have hokL := hA.2.2.2.2
        c0_hsplit_nobound
        · have hvLt : v.toNat < nvBv.toNat := hc
          have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 :=
            cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hvLt) hnvLt64)
          have hv8Lt64 : 8 * v.toNat < 2 ^ 64 :=
            Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hvLt (by decide)) hnv8Lt64
          refine lfk_join1 (LfkCleanFullState accB okIn nvBv.toNat accIn Frest (v.toNat + 1))
            (fun okN mN hw => by
              c0fg; exact ihV okN (v + (1 : Val i64)) mN (by rw [hv1]; exact lfk_sub_lt_succ hvLt)
                ⟨hv1.symm ▸ Nat.succ_le_succ (Nat.zero_le _), hv1.symm ▸ Nat.succ_le_of_lt hvLt,
                 by rw [hv1]; exact hw⟩) (fun _ hJv => ?_)
          c0fg; refine wp_load_acc64 accB v.toNat (haLL.symm ▸ hvLt) hmL
            (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat hv8Lt64]) ?_
          c0_hsplit_nobound
          · c0fg; refine wp_store_acc64 accB v.toNat (haLL.symm ▸ hvLt) hmL
              (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat hv8Lt64]) fun mN hmN => ?_
            dsimp only [Arg.val] at hmN; c0fg
            refine hJv 0#64 mN ⟨Or.inl rfl, accL.set v.toNat 0#64,
              by rw [List.length_set]; exact haLL, hmN, fun i hi => ?_, fun i hi1 hi2 => ?_,
              fun h => absurd h (by decide)⟩
            · by_cases hie : i = v.toNat
              · subst hie; exact gd_eq_m2 _ _ _ _ (haLL.symm ▸ hvLt)
              · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]
                exact hzL i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hie)
            · rw [gd_ne_m2 _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_succ_le hi2))]
              exact hrestL i hi1 (Nat.le_of_succ_le hi2)
          · have hv0 : accIn.getD v.toNat 0#64 = 0#64 := by
              have h1 : accL.getD v.toNat 0#64 = 0#64 := hc
              rwa [hrestL v.toNat hvLt (Nat.le_refl _)] at h1
            c0fg; refine hJv okL ml ⟨hokL01, accL, haLL, hmL, fun i hi => ?_,
              fun i hi1 hi2 => hrestL i hi1 (Nat.le_of_succ_le hi2),
              fun h1 => ⟨(hokL h1).1, fun i hi => ?_⟩⟩
            · by_cases hie : i = v.toNat
              · subst hie; rw [hrestL v.toNat hvLt (Nat.le_refl _)]; exact hv0
              · exact hzL i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hie)
            · by_cases hie : i = v.toNat
              · subst hie; exact hv0
              · exact (hokL h1).2 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hie)
        · have hvEq : v.toNat = nvBv.toNat := Nat.le_antisymm hvLe (Nat.le_of_not_lt hc)
          rw [hvEq] at hzL hokL; c0fg; exact hJcl okL accL ml ⟨hokL01, haLL, hmL, hzL, hokL⟩
  · c0fg; refine wp_load_acc64 accB 0 (haInL.symm ▸ hnvPos) hmAcc0
      (by dsimp only [Arg.val]; simp) ?_
    c0_hsplit_nobound
    · c0fg; refine wp_store_acc64 accB 0 (haInL.symm ▸ hnvPos) hmAcc0
        (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_; dsimp only [Arg.val] at hm1; c0fg
      exact hJ0 0#64 (accIn.set 0 0#64) m1 ⟨Or.inl rfl, by rw [List.length_set]; exact haInL,
        hm1, gd_eq_m2 _ 0 _ _ (haInL.symm ▸ hnvPos),
        fun v _ hv1 => gd_ne_m2 _ 0 v _ _ (Nat.ne_of_lt hv1), fun h => absurd h (by decide)⟩
    · have ha0 : accIn.getD 0 0#64 = 0#64 := hc
      c0fg; exact hJ0 okIn accIn mIn ⟨hokIn01, haInL, hmAcc0, ha0, fun _ _ _ => rfl,
        fun h1 => ⟨h1, ha0⟩⟩

private def LfkHypStepState (pC accB : Val i64) (d : DagView) (cert : List UInt8)
    (h : Linarith.LinHyp) (vmapTids : List UInt32) (nv arithSort tight : Nat) (scale g : Int)
    (aTid bTid : UInt32) (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (R_hyp F_rest : Mem 64 → Prop) (jN : Nat) (hjLe : jN ≤ h.terms.length) (okL : BitVec 64)
    (ml : Mem 64) : Prop :=
  (okL = 0#64 ∨ okL = 1#64) ∧ ∃ accJ : List (BitVec 64), accJ.length = nv ∧
    (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ ⋆ MatchFastF fMode accJ F_rest) ml ∧
    (okL = 1#64 →
      (∀ k (hk : k < jN), (h.terms[k]'(Nat.lt_of_lt_of_le hk hjLe)).var < nv) ∧
      LfkAccBnd accJ nv ∧
      MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid accJ (h.terms.take jN))
private theorem wp_match_lfk_hyp_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m3' : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {pC hypPtr fscr accB nvBv fmBv ok2 ntBv : Val i64} {d : DagView}
    {cert hypBs : List UInt8} {h : Linarith.LinHyp} {vmapTids : List UInt32}
    {auxOff arithSort tight : Nat} {scale g : Int} {aTid bTid : UInt32}
    {acc3' : List (BitVec 64)} {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {R_hyp F_rest : Mem 64 → Prop} {Jhyp : Cont [i64]}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 : _}
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hhypCase : (hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
      (∃ hypOff : Nat, R_hyp = emp ∧ hypPtr = pC + BitVec.ofNat 64 (auxOff + hypOff) ∧
        auxOff + hypOff + hypBs.length ≤ cert.length ∧
        hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length))
    (hhLenNt : 8 * (1 + 2 * h.terms.length) ≤ hypBs.length)
    (hhypFitLen : hypBs.length < 2 ^ 64)
    (htermsEq : h.terms = (List.range h.terms.length).map fun j =>
      { var := (auxRd64 hypBs (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 hypBs (8 * (2 + 2 * j))).toInt })
    (hntNat : ntBv.toNat = h.terms.length)
    (hnvLe : nvBv.toNat ≤ 0x04000001) (hvmapLen : vmapTids.length = nvBv.toNat - 1)
    (hfm0 : fmBv = 0#64 → fMode = none)
    (hfm1 : fmBv ≠ 0#64 → ∃ htCap htWs, fMode = some (fscr, htCap, htWs) ∧
      16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧
      accB = fscr + BitVec.ofNat 64 (1056 + 4 * htCap))
    (hok2_01 : ok2 = 0#64 ∨ ok2 = 1#64) (ha3'L : acc3'.length = nvBv.toNat)
    (hm3' : (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB acc3' ⋆
      MatchFastF fMode acc3' F_rest) m3')
    (hok3' : ok2 = 1#64 → LfkAccBnd acc3' nvBv.toNat ∧
      MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid acc3' (h.terms.take 0))
    (hJhyp : ∀ (ok3 : BitVec 64) (mlF : Mem 64), (ok3 = 0#64 ∨ ok3 = 1#64) →
      (∃ accF : List (BitVec 64), accF.length = nvBv.toNat ∧
        (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accF ⋆
          MatchFastF fMode accF F_rest) mlF ∧
        (ok3 = 1#64 → (∀ k (hk : k < h.terms.length), (h.terms[k]'hk).var < nvBv.toNat) ∧
          MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid accF h.terms)) →
      Jhyp (ok3, ()) mlF) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i64 .bool h1) (.var ok2, .imm 1, ())) fun cok =>
       .jnz (.var cok.1) (.group (sig := [[i64, i64]]) (fun Jj => .cons (fun q =>
         .let_ (Op.mk (.cmp .ult i64 .bool h2) (.var q.2.1, .var ntBv, ())) fun cj =>
         .jnz (.var cj.1) (.let_ (Op.mk (.cmp .eq i64 .bool h3) (.var q.1, .imm 1, ())) fun co =>
           .jnz (.var co.1) (.let_ (Op.mk (.shl i64) (.var q.2.1, .imm 1, ())) fun j2a =>
             .let_ (Op.mk (.add i64) (.imm 1, .var j2a.1, ())) fun o1a =>
             .let_ (Op.mk (.shl i64) (.var o1a.1, .imm 3, ())) fun o1b =>
             .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
               (.var hypPtr, .var o1b.1, ()) fun tv =>
             .let_ (Op.mk (.shl i64) (.var q.2.1, .imm 1, ())) fun j2b =>
             .let_ (Op.mk (.add i64) (.imm 2, .var j2b.1, ())) fun o2a =>
             .let_ (Op.mk (.shl i64) (.var o2a.1, .imm 3, ())) fun o2b =>
             .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
               (.var hypPtr, .var o2b.1, ()) fun tc =>
             .group (sig := [[i64]]) (fun _ => .cons (fun qn =>
               .let_ (Op.mk (.add i64) (.var q.2.1, .imm 1, ())) fun j1 =>
               .jump Jj.1 (.var qn.1, .var j1.1, ())) .nil) fun Jst =>
               .let_ (Op.mk (.cmp .uge i64 .bool h4) (.var tv.1, .var nvBv, ())) fun ctv =>
               .jnz (.var ctv.1) (.jump Jst.1 (.imm 0, ()))
                 (.let_ (Op.mk (.add i64) (.var tc.1, .imm 4503599627370495, ())) fun tcS =>
                  .let_ (Op.mk (.cmp .ugt i64 .bool h5)
                    (.var tcS.1, .imm 9007199254740990, ())) fun ctc =>
                  .jnz (.var ctc.1) (.jump Jst.1 (.imm 0, ()))
                    (.let_ (Op.mk (.mul i64) (.var tv.1, .imm 8, ())) fun ao =>
                     .let_ (Op.mk (.add i64) (.var accB, .var ao.1, ())) fun ap =>
                     .load i64 (.var ap.1) fun av =>
                     .let_ (Op.mk (.sub i64) (.var av, .var tc.1, ())) fun nv =>
                     .group (sig := [[i64]])
                       (fun _ => .cons (fun qn2 => .jump Jst.1 (.var qn2.1, ())) .nil) fun Jst2 =>
                       .let_ (Op.mk (.add i64) (.var nv.1, .imm 4503599627370495, ())) fun nvS =>
                       .let_ (Op.mk (.cmp .ugt i64 .bool h6)
                         (.var nvS.1, .imm 9007199254740990, ())) fun cnv =>
                       .jnz (.var cnv.1) (.jump Jst2.1 (.imm 0, ()))
                         (.let_ (Op.mk (.mul i64) (.var tv.1, .imm 8, ())) fun ao2 =>
                          .let_ (Op.mk (.add i64) (.var accB, .var ao2.1, ())) fun ap2 =>
                          .store (.var nv.1) (.var ap2.1) (.group (sig := [[]])
                            (fun _ => .cons (fun _ => .jump Jst2.1 (.var q.1, ())) .nil) fun Jd =>
                            .let_ (Op.mk (.cmp .ne i64 .bool h7) (.var fmBv, .imm 0, ())) fun cfm =>
                            .jnz (.var cfm.1)
                              (.let_ (Op.mk (.cmp .ne i64 .bool h8)
                                (.var tv.1, .imm 0, ())) fun ctv0 =>
                               .jnz (.var ctv0.1)
                                 (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun z0 =>
                                  .let_ (Op.mk (.mul i64) (.var z0.1, .imm 8, ())) fun o0 =>
                                  .let_ (Op.mk (.add i64) (.var fscr, .var o0.1, ())) fun p0a =>
                                  .load i64 (.var p0a.1) fun nd => .group (sig := [[]])
                                    (fun _ => .cons (fun _ => .jump Jd.1 ()) .nil) fun Jnd =>
                                    .let_ (Op.mk (.cmp .ult i64 .bool h9)
                                      (.var nd, .imm 256, ())) fun cnd =>
                                    .jnz (.var cnd.1)
                                      (.let_ (Op.mk (.add i64) (.var fscr, .imm 32, ())) fun pD =>
                                       .let_ (Op.mk (.mul i64) (.var nd, .imm 4, ())) fun dOff =>
                                       .let_ (Op.mk (.add i64)
                                         (.var pD.1, .var dOff.1, ())) fun dA =>
                                       .let_ (Op.mk (.trunc 64 32) (.var tv.1, ())) fun tvT =>
                                       .store (.var tvT.1) (.var dA.1)
                                         (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun z1 =>
                                          .let_ (Op.mk (.mul i64) (.var z1.1, .imm 8, ())) fun o1 =>
                                          .let_ (Op.mk (.add i64)
                                            (.var fscr, .var o1.1, ())) fun p0b =>
                                          .let_ (Op.mk (.add i64) (.var nd, .imm 1, ())) fun nd1 =>
                                          .store (.var nd1.1) (.var p0b.1) (.jump Jnd.1 ())))
                                      (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun z2 =>
                                       .let_ (Op.mk (.mul i64) (.var z2.1, .imm 8, ())) fun o2 =>
                                       .let_ (Op.mk (.add i64) (.var fscr, .var o2.1, ())) fun pO =>
                                       .store (.imm (t := i64) 1) (.var pO.1) (.jump Jnd.1 ())))
                                 (.jump Jd.1 ())) (.jump Jd.1 ()))))))
             (.jump Jhyp (.var q.1, ()))) (.jump Jhyp (.var q.1, ()))) .nil)
         (fun Jj => .jump Jj.1 (.var ok2, .imm 0, ()))) (.jump Jhyp (.var ok2, ()))) m3' := by
  c0_hsplit_nobound
  · rcases hok3' hc with ⟨hacc3'B, hsum0'⟩
    let HSt := LfkHypStepState pC accB d cert h vmapTids nvBv.toNat arithSort tight scale g aTid
      bTid fMode R_hyp F_rest
    have hnv8Lt64 : 8 * nvBv.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnvLe) (by decide)
    refine lfk_loop2 (fun okL j mlJ => ∃ hjLe : j.toNat ≤ h.terms.length, HSt j.toNat hjLe okL mlJ)
      (fun _ j => h.terms.length - j.toNat)
      (fun _ hJj => by
        c0fg; exact hJj ok2 0#64 m3' ⟨Nat.zero_le _, hok2_01, acc3', ha3'L, hm3', fun _ =>
          ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), hacc3'B, hsum0'⟩⟩)
      (fun _ okL j mlJ hz ihJ => ?_)
    rcases hz with ⟨hjLe, hS⟩; dsimp only [HSt, LfkHypStepState] at hS
    have hokL01 := hS.1; rcases hS.2 with ⟨accJ, hA⟩
    have haJL := hA.1; have hmJ := hA.2.1; have hokLOk := hA.2.2
    c0_hsplit_nobound
    · have hjLt : j.toNat < h.terms.length := Nat.lt_of_lt_of_eq hc hntNat
      c0_hsplit_nobound
      · rcases hokLOk hc with ⟨hvarsJ, haccJB, hsumJ⟩
        have h2j1Le : 2 * j.toNat + 2 ≤ 2 * h.terms.length := by
          have := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hjLt); rwa [Nat.mul_succ] at this
        have h24jLe : 8 * (2 + 2 * j.toNat) + 8 ≤ hypBs.length := by
          rw [show 8 * (2 + 2 * j.toNat) + 8 = 8 * (1 + (2 * j.toNat + 2)) by
            rw [← Nat.mul_succ, Nat.add_comm 2 (2 * j.toNat), Nat.add_comm 1 (2 * j.toNat + 2)]]
          exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left h2j1Le 1)) hhLenNt
        have h16jLt : 8 * (1 + 2 * j.toNat) + 8 ≤ hypBs.length :=
          Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8
            (Nat.add_le_add_right (by decide : 1 ≤ 2) _)) 8) h24jLe
        have hj8Lt : 8 * (2 + 2 * j.toNat) < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) h24jLe) hhypFitLen
        rcases bv64_hyp_off1 (j := j) hj8Lt with ⟨hoff1, hoff2⟩
        have hmJHyp : (bytes pC cert ⋆ R_hyp ⋆
            (array (t := i64) accB accJ ⋆ MatchFastF fMode accJ F_rest)) mlJ := (by fperm hmJ)
        c0fg; refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmJHyp
          (by dsimp only [Arg.val]; rw [hoff1]; exact h16jLt) ?_; c0fg
        refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmJHyp
          (by dsimp only [Arg.val]; rw [hoff2]; exact h24jLe) ?_
        let tvBv := auxRd64 hypBs (((1 : Val i64) + (j <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat
        let tcBv := auxRd64 hypBs (((2 : Val i64) + (j <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat
        have hj1 : (j + (1 : Val i64)).toNat = j.toNat + 1 :=
          cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjLt) (hntNat ▸ ntBv.isLt))
        have htermJ : h.terms[j.toNat]'hjLt = ⟨tvBv.toNat, tcBv.toInt⟩ := by
          have hget := congrArg (·[j.toNat]?) htermsEq
          rw [List.getElem?_eq_getElem hjLt, List.getElem?_map, List.getElem?_range hjLt] at hget
          have h1 := Option.some.inj hget; dsimp only [tvBv, tcBv]; rw [hoff1, hoff2]; exact h1
        have hj1Le : j.toNat + 1 ≤ h.terms.length := Nat.succ_le_of_lt hjLt
        refine lfk_join1 (HSt (j.toNat + 1) hj1Le) (fun okN mN hw => by
            c0fg; refine ihJ okN (j + (1 : Val i64)) mN (by rw [hj1]; exact lfk_sub_lt_succ hjLt)
              ⟨hj1.symm ▸ hj1Le, ?_⟩; simp only [hj1]; exact hw) (fun _ hJst => ?_)
        let hfailSt := hJst 0#64 mlJ ⟨Or.inl rfl, accJ, haJL, hmJ, fun h => absurd h (by decide)⟩
        c0_hstep_nobound; jzr hfailSt, htvLtB
        c0_hstep_nobound; c0_hstep_nobound; jzr hfailSt, htcBndB
        have htvLt : tvBv.toNat < nvBv.toNat := by
          dsimp only [Arg.val] at htvLtB; rw [BitVec.ule, decide_eq_false_iff_not] at htvLtB
          exact Nat.lt_of_not_ge htvLtB
        have htvFit : 8 * tvBv.toNat < 2 ^ 64 :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_left htvLt (by decide)) hnv8Lt64
        rcases bv64_bounds52_of_ugt_false (x := tcBv) htcBndB with ⟨htcLo, htcHi⟩
        have hmJA : (array (t := i64) accB accJ ⋆
            (bytes pC cert ⋆ R_hyp ⋆ MatchFastF fMode accJ F_rest)) mlJ := (by fperm hmJ)
        c0fg; refine wp_load_acc64 accB tvBv.toNat (haJL.symm ▸ htvLt) hmJA
          (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat htvFit]) ?_; c0fg
        refine lfk_join1 (HSt (j.toNat + 1) hj1Le)
          (fun okN mN hN => by c0fg; exact hJst okN mN hN) (fun _ hJst2 => ?_)
        c0_hstep_nobound; c0_hstep_nobound
        jzr (hJst2 0#64 mlJ ⟨Or.inl rfl, accJ, haJL, hmJ, fun h => absurd h (by decide)⟩), hnvBndB
        rcases bv64_bounds52_of_ugt_false (x := accJ.getD tvBv.toNat 0#64 - tcBv) hnvBndB with
          ⟨hnvLo, hnvHi⟩
        have hcurB := haccJB tvBv.toNat htvLt
        have hsubExact := lfk_sub_toInt_exact hcurB.1 hcurB.2 htcLo htcHi
        c0fg; refine wp_store_acc64 accB tvBv.toNat (haJL.symm ▸ htvLt) hmJA
          (by dsimp only [Arg.val]; rw [cpc_bv64_mul8_eq_ofNat htvFit]) fun mlJ1 hmJ1 => ?_
        dsimp only [Arg.val] at hmJ1
        let accJ1 := accJ.set tvBv.toNat (accJ.getD tvBv.toNat 0#64 - tcBv)
        have hpost1 : (∀ k (hk : k < j.toNat + 1),
            (h.terms[k]'(Nat.lt_of_lt_of_le hk hj1Le)).var < nvBv.toNat) ∧ LfkAccBnd accJ1
            nvBv.toNat ∧ MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid accJ1
              (h.terms.take (j.toNat + 1)) := by
          refine ⟨fun k hk => ?_, fun i hi => ?_,
            match_sub_step_eval hvmapLen haJL hjLt htvLt htermJ hsubExact hsumJ⟩
          · by_cases hkj : k < j.toNat
            · exact hvarsJ k hkj
            · have hkEq := lfk_eq_of_lt_succ hk hkj; subst hkEq; rw [htermJ]; exact htvLt
          · by_cases hie : i = tvBv.toNat
            · subst hie; rw [gd_eq_m2 _ _ _ _ (haJL.symm ▸ htvLt)]; exact ⟨hnvLo, hnvHi⟩
            · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]; exact haccJB i hi
        refine wp_join_grp (ts := []) (fun _ mlJ2 => (bytes pC cert ⋆ R_hyp ⋆
            array (t := i64) accB accJ1 ⋆ MatchFastF fMode accJ1 F_rest) mlJ2) (fun _ mlJ2 hmJ2 =>
          by c0fg; exact hJst2 okL mlJ2 ⟨hokL01, accJ1, by rw [List.length_set]; exact haJL, hmJ2,
               fun _ => hpost1⟩) (fun _ hJd => ?_)
        c0_hsplit_nobound
        · have hfmNe : fmBv ≠ 0#64 := hc
          c0_hsplit_nobound
          · have htvNe : tvBv.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq h0)
            rcases hfm1 hfmNe with ⟨htCap, htWs, hfEq, hhtLo, hhtHi, hhtL, haccBEq⟩
            have hmF1 : (MatchFastF (some (fscr, htCap, htWs)) accJ F_rest ⋆
                (array (t := i64) accB accJ1 ⋆ bytes pC cert ⋆ R_hyp)) mlJ1 := by
              rw [← hfEq]; fperm hmJ1
            rcases sep_mfast_elim hmF1 with ⟨nd, ovf, dirty, hndLe, hovfLe, hdL, hcov, hmF2⟩
            let hdr0 : List (BitVec 64) := [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
              BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)]
            have hmFh0 : (array (t := i64) fscr hdr0 ⋆ (array (t := i32) (fscr + 32#64) dirty ⋆
                array (t := i32) (fscr + 1056#64) htWs ⋆ F_rest ⋆ array (t := i64) accB accJ1 ⋆
                bytes pC cert ⋆ R_hyp)) mlJ1 := by dsimp only [hdr0]; fperm hmF2
            c0fg; refine wp_load_acc64 fscr 0 (by simp [hdr0]) hmFh0
              (by dsimp only [Arg.val]; simp) ?_
            have hndNat : (BitVec.ofNat 64 nd).toNat = nd :=
              cpc_bv64_ofNat_lt (Nat.lt_of_le_of_lt hndLe (by decide))
            refine wp_join_grp (ts := []) (fun _ mlJ2 => (bytes pC cert ⋆ R_hyp ⋆
                array (t := i64) accB accJ1 ⋆ MatchFastF (some (fscr, htCap, htWs)) accJ1 F_rest)
                mlJ2) (fun _ mlJ2 hmJ2 => by c0fg; exact hJd () mlJ2 (hfEq.symm ▸ hmJ2))
              (fun _ hJnd => ?_)
            c0_hsplit_nobound
            · have hndLt : nd < 256 := by
                change (BitVec.ofNat 64 nd).toNat < 256 at hc; rwa [hndNat] at hc
              have hmDirty : (array (t := i32) (fscr + 32#64) dirty ⋆ (array (t := i64) fscr hdr0 ⋆
                  array (t := i32) (fscr + 1056#64) htWs ⋆ F_rest ⋆ array (t := i64) accB accJ1 ⋆
                  bytes pC cert ⋆ R_hyp)) mlJ1 := by fperm [hdr0] hmF2
              have hnd4Lt64 : 4 * (BitVec.ofNat 64 nd).toNat < 2 ^ 64 := by
                rw [hndNat]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hndLt (by decide))
                  (by decide)
              c0fg; refine wp_store_u32_m2 (fscr + 32#64) nd (hdL.symm ▸ hndLt) hmDirty
                (by dsimp only [Arg.val]; change (fscr + 32#64) + (BitVec.ofNat 64 nd) * (4 : Val
                    i64) = _; rw [cpc_bv64_mul4_eq_ofNat hnd4Lt64, hndNat]) fun mD1 hmD1 => ?_
              dsimp only [Arg.val] at hmD1; c0fg
              have hmFhD : (array (t := i64) fscr hdr0 ⋆ (array (t := i32) (fscr + 32#64)
                  (dirty.set nd (BitVec.setWidth 32 tvBv)) ⋆ array (t := i32) (fscr + 1056#64) htWs
                  ⋆ F_rest ⋆ array (t := i64) accB accJ1 ⋆ bytes pC cert ⋆ R_hyp)) mD1 := by
                fperm hmD1
              refine wp_store_acc64 fscr 0 (by simp [hdr0]) hmFhD (by dsimp only [Arg.val]; simp)
                fun mD2 hmD2 => ?_; dsimp only [Arg.val] at hmD2; c0fg
              have hset0 : hdr0.set 0 (hdr0.getD 0 0#64 + (1 : Val i64)) =
                  [BitVec.ofNat 64 (nd + 1), BitVec.ofNat 64 ovf, BitVec.ofNat 64 (htCap - 1),
                   BitVec.ofNat 64 (1056 + 4 * htCap)] := by simp [hdr0, List.set, BitVec.ofNat_add]
              have htvT : BitVec.setWidth 32 tvBv = BitVec.ofNat 32 tvBv.toNat :=
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
              rw [hset0, htvT] at hmD2
              have hcov1 : LfkDirtyCovers accJ1 (dirty.set nd (BitVec.ofNat 32 tvBv.toNat)) (nd + 1)
                  ovf := lfkDirtyCovers_set_push (hdL.symm ▸ hndLt)
                (Nat.lt_of_lt_of_le htvLt (Nat.le_trans hnvLe (by decide))) hcov
              have hmOut := sep_mfast_intro (Nat.succ_le_of_lt hndLt) hovfLe (by
                rw [List.length_set]; exact hdL) hcov1 ((by fperm hmD2) : (array (t := i64) fscr
                  [BitVec.ofNat 64 (nd + 1), BitVec.ofNat 64 ovf, BitVec.ofNat 64 (htCap - 1),
                   BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆ array (t := i32) (fscr + 32#64)
                  (dirty.set nd (BitVec.ofNat 32 tvBv.toNat)) ⋆ array (t := i32) (fscr + 1056#64)
                  htWs ⋆ F_rest ⋆ (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ1)) mD2)
              exact hJnd () mD2 (by fperm hmOut)
            · c0fg; refine wp_store_acc64 fscr 1 (by simp [hdr0]) hmFh0
                (by dsimp only [Arg.val]; rfl) fun mO1 hmO1 => ?_
              dsimp only [Arg.val] at hmO1; c0fg
              have hset1 : hdr0.set 1 (1 : Val i64) = [BitVec.ofNat 64 nd, BitVec.ofNat 64 1,
                  BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] := rfl
              rw [hset1] at hmO1
              have hmOut := sep_mfast_intro hndLe (Nat.le_refl 1) hdL (lfkDirtyCovers_set_ovf
                (accWs := accJ) (v := tvBv.toNat) (nv := accJ.getD tvBv.toNat 0#64 - tcBv))
                ((by fperm hmO1) : (array (t := i64) fscr [BitVec.ofNat 64 nd, BitVec.ofNat 64 1,
                   BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆ array
                  (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
                  F_rest ⋆ (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ1)) mO1)
              exact hJnd () mO1 (by fperm hmOut)
          · have htv0 : tvBv.toNat = 0 := congrArg BitVec.toNat hc; c0fg
            have hmJ1' : (MatchFastF fMode accJ1 F_rest ⋆ (bytes pC cert ⋆ R_hyp ⋆
                array (t := i64) accB accJ1)) mlJ1 := by
              dsimp only [accJ1]; rw [htv0] at hmJ1 ⊢; exact mfast_set0 (by fperm [tcBv] hmJ1)
            exact hJd () mlJ1 (by fperm hmJ1')
        · have hf0 := hfm0 hc; c0fg
          exact hJd () mlJ1 (hf0.symm ▸ by fperm [MatchFastF] (hf0 ▸ hmJ1))
      · have hokL0 : okL = 0#64 := hokL01.resolve_right hc
        c0fg; exact hJhyp okL mlJ hokL01 ⟨accJ, haJL, hmJ, fun h1 =>
          absurd (hokL0.symm.trans h1) (by decide)⟩
    · have hjEq : j.toNat = h.terms.length := Nat.le_antisymm hjLe (Nat.le_of_not_lt (hntNat ▸ hc))
      c0fg; refine hJhyp okL mlJ hokL01 ⟨accJ, haJL, hmJ, fun h1 => ?_⟩
      rcases hokLOk h1 with ⟨hvarsJ, _, hsumJ⟩
      exact ⟨fun k hk => hvarsJ k (hjEq ▸ hk), by simpa only [hjEq, List.take_length] using hsumJ⟩
  · have hok2_0 : ok2 = 0#64 := hok2_01.resolve_right hc
    c0fg; exact hJhyp ok2 m3' hok2_01 ⟨acc3', ha3'L, hm3', fun h1 =>
      absurd (hok2_0.symm.trans h1) (by decide)⟩

section LfkMem
variable {in0Ptr certPtr workPtr accB : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
  {nVars remB : Nat} {accWs : List (BitVec 64)} {R_hyp F : Mem 64 → Prop}
  {fMode : Option (BitVec 64 × Nat × List (BitVec 32))} {m : Mem 64}
private theorem match_mem_to_hyp
    (hm : MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB accWs R_hyp
      fMode F m) :
    (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs ⋆
      MatchFastF fMode accWs (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
        region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F)) m := by
  let F_rest := bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
    region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F
  have h1 : (MatchFastF fMode accWs F_rest ⋆
      (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs)) m := by
    cases fMode with
    | none => fperm [MatchAtomAccMem, MatchFastF] hm
    | some p =>
      rcases p with ⟨fs, hc, hw⟩
      have hmF : (MatchFastF (some (fs, hc, hw)) accWs F ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
           array (t := i64) accB accWs ⋆
           region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) m := by fperm [MatchAtomAccMem] hm
      rcases sep_mfast_elim hmF with ⟨nd, ovf, dr, hnd, hovf, hdL, hcov, hmA⟩
      exact sep_mfast_intro hnd hovf hdL hcov (by fperm hmA)
  fperm h1
private theorem match_mem_of_hyp
    (hm : (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs ⋆
      MatchFastF fMode accWs (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
        region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F)) m) :
    MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB accWs R_hyp fMode F m := by
  let F_rest := bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
    region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F
  cases fMode with
  | none => fperm [MatchAtomAccMem, MatchFastF] hm
  | some p =>
    rcases p with ⟨fs, hc, hw⟩
    have hmF : (MatchFastF (some (fs, hc, hw)) accWs F_rest ⋆
        (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs)) m := by fperm hm
    rcases sep_mfast_elim hmF with ⟨nd, ovf, dr, hnd, hovf, hdL, hcov, hmA⟩
    have hmB := sep_mfast_intro hnd hovf hdL hcov ((by fperm hmA) :
      (array (t := i64) fs [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf, BitVec.ofNat 64 (hc - 1),
         BitVec.ofNat 64 (1056 + 4 * hc)] ⋆ array (t := i32) (fs + 32#64) dr ⋆
       array (t := i32) (fs + 1056#64) hw ⋆ F ⋆
       (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
        array (t := i64) accB accWs ⋆ region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) m)
    fperm [MatchAtomAccMem] hmB
end LfkMem

local fc_recipe! step_match_lfk_cleanup := "
  c0_hsplit_nobound
  · rcases hfm1 hc with ⟨htCap, htWs, h1⟩
    have hmF' : MatchAtomAccMem (st).in0_ptr (st).cert_ptr workPtr accB in0 cert st nVars remB accF
        R_hyp (some (scratchPtr, htCap, htWs)) F mlF := h1.1 ▸ hmF
    have hmUnf : (MatchFastF (some (scratchPtr, htCap, htWs)) accF F ⋆
        (bytes (st).in0_ptr in0 ⋆ bytes (st).cert_ptr cert ⋆ bytes workPtr (st).toBytes ⋆ R_hyp ⋆
         array (t := i64) accB accF ⋆ region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) mlF :=
      by fperm [MatchAtomAccMem] hmF'
    rcases sep_mfast_elim hmUnf with ⟨nd, ovf, dirty, hndLe, hovfLe, hdL, hcov, hmF0⟩
    refine wp_match_lfk_fast_cleanup (remB := remB) (htWs := htWs)
      (R_fr := bytes (st).in0_ptr in0 ⋆ bytes (st).cert_ptr cert ⋆ bytes workPtr (st).toBytes ⋆
        R_hyp ⋆ F)
      hnvPos hnvLe hndLe hovfLe hdL haFL h1.2.2.2.2.2.1 hok3_01 hcov (by fperm hmF0)
      fun okOut mOut hokOut01 hmReady hokOut =>
      hQ okOut mOut hokOut01 (by rw [h1.2.2.2.2.2.2.2.1]; fperm hmReady) fun h1' =>
        hFinish (hokOut h1').1 (hokOut h1').2
  · have h0 := hfm0 hc
    have hscrFit : (scratchPtr).toNat + scrLen < 2 ^ 64 := h0.2.2.2.2.2.2.2.2.2.1.symm ▸ hwFit
    have hmF0 : MatchAtomAccMem (st).in0_ptr (st).cert_ptr workPtr scratchPtr in0 cert st nVars
        (scrLen - 8 * nVars) accF R_hyp none F mlF := by
      rw [← h0.1, ← h0.2.1, ← h0.2.2.2.2.1]; exact hmF
    have hregF := match_mem_to_reg h0.2.2.2.2.2.2.2.2.1 hscrFit haFL hmF0
    have hret0_sl := hret0_reg mlF (by rw [h0.2.2.2.2.2.1]; exact hregF)
    frecipe cclfk_ret0 hret0_sl hok3Ne
    have hok3_1 : ok3 = 1#64 := (hok3_01).resolve_left hok3Ne
    exact wp_match_lfk_zero_check hnvLe haFL (h0.2.1.symm ▸ match_mem_focus_arr.mp hmF0) hret0_sl
      fun hzV => hQ 1#64 mlF (Or.inr rfl) (by rw [h0.2.2.2.2.2.1]; exact hregF)
        (fun _ => hFinish hok3_1 hzV)"
local fc_recipe! step_match_lfk_gcd := "
  c0_hsplit_nobound
  · have hok2 := hok2Ok hc
    refine wp_match_lfk_gcd_norm hGcd64 hnvLe hsc1 hscHi ha3L hok2.1
      (match_mem_focus_arr.mp hm3) fun m3' hg => ?_
    rcases hg with ⟨gBv, acc3', hgr⟩
    have hm3'' : MatchAtomAccMem (st).in0_ptr (st).cert_ptr workPtr accB in0 cert st
        nVars remB acc3' R_hyp fMode F m3' := by
      have h1 : (MatchFastF fMode acc3' F ⋆
          (bytes (st).in0_ptr in0 ⋆ bytes (st).cert_ptr cert ⋆ bytes workPtr (st).toBytes ⋆ R_hyp ⋆
           array (t := i64) accB acc3' ⋆
           region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) m3' :=
        mfast_div (hgr.2.2.2.1.trans (ha3L).symm) hgr.1 (by rw [ha3L]; exact hgr.2.2.2.2.2.2)
          (by fperm hgr.2.2.2.2.1)
      fperm [MatchAtomAccMem] h1
    exact hJgn gBv acc3' m3' ⟨hgr.1, hgr.2.1, fun hi => hgr.2.2.1 (hscInt hi),
      fun ha0 => hgr.2.2.1 (hscAs0 ha0), hgr.2.2.2.1, hm3'', fun _ =>
      ⟨hgr.2.2.2.2.2.1, match_div_eval hnvPos ha3L hgr.2.2.2.1 (fun ha0 => hgr.2.2.1 (hscAs0 ha0))
        hgr.2.2.2.2.2.2 hok2.2⟩⟩
  · have hok2_0 : ok2 = 0#64 := (hok2_01).resolve_right hc
    c0fg; exact hJgn 1#64 acc3 m3 ⟨by decide, by decide, fun _ => rfl, fun _ => rfl, ha3L,
      hm3, fun h => absurd (hok2_0.symm.trans h) (by decide)⟩"
local fc_recipe! step_match_lfk_accb := "
  c0_hsplit_nobound
  · rcases hfm1 hc with ⟨htCap, htWs, h1⟩; rcases h1.2.2.2.2.2.2.2.2.2.2 with ⟨dirty0, acc0, h2⟩
    c0fg; refine wp_load_acc64 scratchPtr 3 (by simp) h2.2.2.2.1 (by dsimp only [Arg.val]; rfl) ?_
    c0fg; rw [h1.2.2.2.2.2.1] at hJab; exact hJab
  · c0fg; rw [(hfm0 hc).2.1] at hJab; exact hJab"
local fc_recipe! step_match_lfk_ii := "
  c0_hsplit_nobound
  · c0fg; exact hJii 1#32 (Or.inl ⟨rfl, (hsp0).2.1.mp hc⟩)
  · c0fg
    have hneI : (d).nodeSortExt (nr).a0.toNat ≠ .int := fun hI => hc ((hsp0).2.1.mpr hI)
    by_cases has0 : arithSort = 0
    · simp only [has0, ↓reduceIte] at ha0SortOk; exact absurd ha0SortOk hneI
    · simp only [has0, ↓reduceIte] at ha0SortOk
      exact hJii 0#32 (Or.inr ⟨rfl, has0, (ha0SortOk).resolve_left hneI⟩)"
local fc_recipe! step_match_lfk_sp := "
  c0_hsplit_nobound
  · have has0 : arithSort = 0 := congrArg BitVec.toNat hc
    frecipe cclfk_ret0 hret0_m hspEqB
    c0fg; exact hJsp () (by simp [has0, (hsp0).2.1.mp hspEqB])
  · have hasNe0 : arithSort ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
    c0_hsplit_nobound
    · frecipe cclfk_ret0 hret0_m hspRB
      c0fg; exact hJsp () (by simp [hasNe0, (hsp0).2.2.1.mp hspRB])
    · c0fg; exact hJsp () (by simp [hasNe0, (hsp0).2.1.mp hc])"
section LfkDag
variable {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob}
  {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
  {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
private theorem lfk_unwrap_inner_lt
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} {inner : UInt32} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (hun : dagUnwrapNot? ⟨p, c⟩ tid = some inner) : inner.toNat < (⟨p, c⟩ : DagView).nNodes := by
  unfold dagUnwrapNot? at hun
  cases hnrA : (⟨p, c⟩ : DagView).nodeRec? tid with
  | none => simp [hnrA] at hun
  | some nrA =>
    simp only [hnrA, Bool.and_eq_true, beq_iff_eq] at hun
    split at hun
    · rename_i harOp
      have harA : nrA.ar = .inline1 := by
        have h1 := harOp.1; cases hca : nrA.ar <;> first | rfl | (rw [hca] at h1; cases h1)
      have ha0Lt := ((nodeRec_bounds_of_rawDagCtx hctx htid
        hnrA).2.2.2.2.2.2.2.2.2.2.2.1 harA).1
      rw [← Option.some.inj hun]; exact Nat.lt_trans ha0Lt htid
    · cases hun
private theorem lfk_atom_dag_info {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hk : certPtr.toNat + cert.length < 2 ^ 64 →
      rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes →
      allNodes.size = (⟨p, c⟩ : DagView).nNodes →
      (∀ nid (hn : nid < allNodes.size),
        (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
        (allNodes[nid]'hn).sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
        SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) →
      P) : P := by
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  have h1 := hctx.1.2.2; simp only [↓reduceIte] at h1
  have hnb : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes := by
    unfold rawNodeBound DagView.nNodes
    simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1, hinv.2.2.2.2.2.2.1,
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact hk h1.2.1 hnb hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem lfk_nr_inline2_info {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hlt : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr)
    (har2B : (rawNodeRec in0 cert nid).op_ar >>> 16 = 2#32)
    (hneDtB : (rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32 ≠
      BitVec.ofNat 32 NodeOp.dtTester.toUInt16.toNat)
    (hk : nr.ar = .inline2 → nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes →
      nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes →
      (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec →
      ((rawNodeRec in0 cert nid).op_ar &&& 65535).toNat = nr.op.toNat → P) : P := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hlt hnr; dsimp only at hb
  have har2 : nr.ar = .inline2 := by
    rw [hb.2.2.2.2.2.2.2.2.1] at har2B; have h2 := congrArg BitVec.toNat har2B
    cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
  have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := fun hdt =>
    hneDtB (by rw [hb.2.2.2.2.2.2.2.1, hdt])
  have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes := by
    rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
    · exact absurd hbad hneDt
    · exact ⟨Nat.lt_trans h0 hlt, Nat.lt_trans h1 hlt⟩
  have hopRaw : ((rawNodeRec in0 cert nid).op_ar &&& 65535).toNat = nr.op.toNat := by
    change ((rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32).toNat = _
    rw [hb.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide))
  exact hk har2 ha0Lt ha1Lt hb.2.2.2.2.1 hb.2.2.2.2.2.1 hopRaw
end LfkDag
private theorem lfk_neg_bit01 (x : BitVec 64) : (x &&& 1#64) = 0#64 ∨ (x &&& 1#64) = 1#64 := by
  have hm1 : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  by_cases h0 : x.toNat % 2 = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq (by change (x &&& 1#64).toNat = 0; rw [hm1]; exact h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by
      change (x &&& 1#64).toNat = 1; rw [hm1]
      exact lfk_eq_of_lt_succ (Nat.mod_lt _ (by decide)) (fun h => h0 (Nat.lt_one_iff.mp h))))
local fc_recipe! step_match_lfk_unwrap := "
  have hneg01_init := lfk_neg_bit01 negAndSort
  c0_hsplit_nobound
  · c0fg
    cases hun : dagUnwrapNot? d (atomTid).toNat with
    | none => rw [hun] at hc; exact absurd rfl hc
    | some inner =>
      rw [hun] at hc
      have hinNe : inner ≠ noneId := fun hEq => hc (by rw [hEq]; rfl)
      refine hJunw _ _ ⟨lfk_unwrap_inner_lt hctx hatomLt hun, ?_,
        Or.inr ⟨inner, hun, hinNe, rfl, ?_⟩⟩
      · change (1#64 - (negAndSort &&& 1#64)) = 0#64 ∨ (1#64 - (negAndSort &&& 1#64)) = 1#64
        exact hneg01_init.elim (fun h0 => Or.inr (by rw [h0]; rfl))
          (fun h1 => Or.inl (by rw [h1]; rfl))
      · dsimp only [neg]
        change ((1#64 - (negAndSort &&& 1#64)) != 0#64) = !((negAndSort &&& 1#64) != 0#64)
        exact hneg01_init.elim (fun h0 => by rw [h0]; rfl) (fun h1 => by rw [h1]; rfl)
  · c0fg; exact hJunw _ _ ⟨hatomLt, hneg01_init, Or.inl ⟨rfl, rfl⟩⟩"
private def LfkAtomUnwrapPost (d : DagView) (atomTid : Val i32) (neg : Bool)
    (negBv : Val i64) (curBv : Val i32) : Prop :=
  curBv.toNat < d.nNodes ∧ (negBv = 0#64 ∨ negBv = 1#64) ∧
  ((curBv.toNat = atomTid.toNat ∧ (negBv != 0#64) = neg) ∨
   (∃ inner, subUnwrapNot? d atomTid.toNat = some inner ∧ inner ≠ noneId ∧
     curBv.toNat = inner.toNat ∧ (negBv != 0#64) = !neg))
private def LfkAtomAcc1Post (d : DagView) (in0Ptr certPtr workPtr accB : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (nVars remB arithSort : Nat)
    (vmapTids : List UInt32) (acc1 : List (BitVec 64)) (scaleBv : BitVec 64) (aBv : Val i32)
    (R_hyp : Mem 64 → Prop) (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (F : Mem 64 → Prop) (ok1 : Val i64) (acc2 : List (BitVec 64)) (m2 : Mem 64) : Prop :=
  (ok1 = 0#64 ∨ ok1 = 1#64) ∧ acc2.length = nVars ∧
    MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc2 R_hyp fMode F m2 ∧
    (ok1 = 1#64 → LfkAccBnd acc2 nVars ∧
      if arithSort = 0 then ∀ ival, IsIntHom d ival →
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc2.map BitVec.toInt) =
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) +
          scaleBv.toInt * ival aBv.toNat
      else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
        IsRealHom d ival rval →
        let nval (tid : Nat) : R := if d.nodeSortExt tid == .int then RealField.ofInt (ival tid)
          else rval tid
        linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc2.map BitVec.toInt) =
        linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) +
          RealField.ofInt scaleBv.toInt * nval aBv.toNat)
private def LfkAtomAcc2Post (d : DagView) (in0Ptr certPtr workPtr accB : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (nVars remB arithSort tight : Nat)
    (vmapTids : List UInt32) (scaleBv : BitVec 64) (aBv bBv : Val i32) (h : Linarith.LinHyp)
    (R_hyp : Mem 64 → Prop) (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (F : Mem 64 → Prop) (ok2 : Val i64) (acc3 : List (BitVec 64)) (m3 : Mem 64) : Prop :=
  (ok2 = 0#64 ∨ ok2 = 1#64) ∧ acc3.length = nVars ∧
    MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc3 R_hyp fMode F m3 ∧
    (ok2 = 1#64 → LfkAccBnd acc3 nVars ∧
      MatchAccEvalEq d vmapTids arithSort tight scaleBv.toInt 1 (UInt32.ofBitVec aBv)
        (UInt32.ofBitVec bBv) acc3 (h.terms.take 0))
private def LfkAtomGcdPost (d : DagView) (in0Ptr certPtr workPtr accB : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (nVars remB arithSort tight : Nat)
    (vmapTids : List UInt32) (isIntAtom : Bool) (scaleBv ok2 : BitVec 64) (aBv bBv : Val i32)
    (h : Linarith.LinHyp) (R_hyp : Mem 64 → Prop)
    (fMode : Option (BitVec 64 × Nat × List (BitVec 32))) (F : Mem 64 → Prop)
    (gBv : BitVec 64) (acc3' : List (BitVec 64)) (m3' : Mem 64) : Prop :=
  1 ≤ gBv.toNat ∧ gBv.toNat < 0x04000000 ∧ (isIntAtom = true → gBv = 1#64) ∧
    (arithSort = 0 → gBv = 1#64) ∧ acc3'.length = nVars ∧
    MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc3' R_hyp fMode F m3' ∧
    (ok2 = 1#64 → LfkAccBnd acc3' nVars ∧
      MatchAccEvalEq d vmapTids arithSort tight scaleBv.toInt (gBv.toNat : Int)
        (UInt32.ofBitVec aBv) (UInt32.ofBitVec bBv) acc3' (h.terms.take 0))

private def LfkAtomHypPost (d : DagView) (in0Ptr certPtr workPtr accB : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (nVars remB arithSort tight : Nat)
    (vmapTids : List UInt32) (scaleBv gBv : BitVec 64) (aBv bBv : Val i32) (h : Linarith.LinHyp)
    (R_hyp : Mem 64 → Prop) (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (F : Mem 64 → Prop) (ok3 : Val i64) (accF : List (BitVec 64)) (mlF : Mem 64) : Prop :=
  (ok3 = 0#64 ∨ ok3 = 1#64) ∧ accF.length = nVars ∧
    MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB accF R_hyp fMode F mlF ∧
    (ok3 = 1#64 → (∀ k (hk : k < h.terms.length), (h.terms[k]'hk).var < nVars) ∧
      MatchAccEvalEq d vmapTids arithSort tight scaleBv.toInt (gBv.toNat : Int)
        (UInt32.ofBitVec aBv) (UInt32.ofBitVec bBv) accF h.terms)

private c0_subexpr_slice! matchLfkSlice from cpc_match_lfk_atom_body at []
  cut [kMatchRel at [after_call "cpc_unwrap_not", to_group, body 0, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, after_call "cpc_node_spack", to_group, body 0, to_group,
         body 0, after_call "cpc_aux_rd64", to_group, body 0, to_group, body 0, to_group, body 0,
         to_group, body 0, to_group, entry],
       kMatchScale at [after_call "cpc_unwrap_not", to_group, body 0, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, after_call "cpc_node_spack", to_group, body 0, to_group,
         body 0, after_call "cpc_aux_rd64", to_group, body 0, to_group, body 0, to_group, body 0,
         to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, entry],
       kMatchZero at [after_call "cpc_unwrap_not", to_group, body 0, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, after_call "cpc_node_spack", to_group, body 0, to_group,
         body 0, after_call "cpc_aux_rd64", to_group, body 0, to_group, body 0, to_group, body 0,
         to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
         to_group, entry],
       kMatchPostAcc1 at [after_call "cpc_unwrap_not", to_group, body 0, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, after_call "cpc_node_spack", to_group, body 0, to_group,
         body 0, after_call "cpc_aux_rd64", to_group, body 0, to_group, body 0, to_group, body 0,
         to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
         to_group, body 0, to_group, body 0, to_group, body 0]]
public theorem cpc_match_lfk_atom_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hLcm : Γ.Has "cpc_lin_expr_lcm" cpcLinExprLcmSpec)
    (hGcd64 : Γ.Has "cpc_gcd64" cpcGcd64Spec)
    (hAcc : Γ.Has "cpc_lin_accum_expr" cpcLinAccumExprSpec) :
    ∀ xs m Q X, cpcMatchLfkAtomSpec xs m Q X → Func.wp Γ cpc_match_lfk_atom_body xs m Q X := by
  rintro ⟨workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ⟨⟩⟩ m Q X hSpec
  rcases cpc_match_lfk_unify hSpec with
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
     allNodes, st, vmapOff, hypBs, h, accB, lcmScr, scrLen, remB, lcmLen, fMode, R_hyp, ScrInit,
     F, F_lcm, hctx, hwFit, hstEq, hnvPos, hnvLe, hatomLt, hvmPtr, hvmBnd, hhDec, hhypCase,
     hLcmScr, hlcmGe, hlcmEnd, hfm0, hfm1, hm, hmLcm, hLcmBack, hQ⟩
  have hstIn0 : in0Ptr = st.in0_ptr := by rw [hstEq]; rfl
  have hstCert : certPtr = st.cert_ptr := by rw [hstEq]; rfl
  subst hstIn0; subst hstCert; let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  let neg := (negAndSort &&& 1#64) != 0#64
  let arithSort := ((negAndSort >>> 1) &&& 1#64).toNat; let nVars := (negAndSort >>> 32).toNat
  let fmBv : BitVec 64 := (negAndSort >>> 2) &&& 1#64
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
  have hvmapLen : vmapTids.length = nVars - 1 := by simp [vmapTids, auxVmapTids]
  have hret0_reg : ∀ m', (bytes st.in0_ptr in0 ⋆ bytes st.cert_ptr cert ⋆ bytes workPtr st.toBytes ⋆
        R_hyp ⋆ ScrInit ⋆ F) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hret0_m : Q (0#64, ()) m := hret0_reg m hm
  have hret0_lcm : ∀ m', (bytes st.in0_ptr in0 ⋆ bytes st.cert_ptr cert ⋆ bytes workPtr st.toBytes ⋆
        R_hyp ⋆ region lcmScr lcmLen ⋆ F_lcm) m' → Q (0#64, ()) m' :=
    fun m' hm' => hret0_reg m' (hLcmBack m' hm')
  refine lfk_atom_dag_info hctx fun hcertFit hnbEq haNodesSz hnodePack => ?_
  have hdag : RawDagFramed true st.in0_ptr in0 st.cert_ptr cert := hctx.1
  have hasLe : arithSort ≤ 1 := lfk_bit01_le1 _; have hfmLe : fmBv.toNat ≤ 1 := lfk_bit01_le1 _
  rcases decodeOneLfkHyp_unpack hhDec with ⟨hhLen8, hhLenNt, hkDec, htermsLen, htermsEq⟩
  have hhypFitLen : hypBs.length < 2 ^ 64 := hhypCase.elim
    (fun h => Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h.1)
    (fun ⟨_, _, _, hf, _⟩ => Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hf)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit))
  have hmSt : (bytes workPtr st.toBytes ⋆
      (bytes st.in0_ptr in0 ⋆ bytes st.cert_ptr cert ⋆ R_hyp ⋆ ScrInit ⋆ F)) m := by fperm hm
  have hmIn0Cert : (bytes st.in0_ptr in0 ⋆ bytes st.cert_ptr cert ⋆
      (bytes workPtr st.toBytes ⋆ R_hyp ⋆ ScrInit ⋆ F)) m := by fperm hm
  fsplit_wp matchLfkSlice_eq
  refine wp_let_tail4 fun kMatchRel kMatchScale kMatchZero kMatchPostAcc1
    hkMatchRel hkMatchScale hkMatchZero hkMatchPostAcc1 => ?_
  unfold matchLfkSlice
  refine wp_load_state_0 hmSt rfl ?_; c0fg
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_; c0fg
  c0_hcall hUnwrap; refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx,
    hatomLt, hmIn0Cert, ?_⟩
  refine lfk_join2_mem (LfkAtomUnwrapPost d atomTid neg) (fun negBv curBv hx => ?_)
    (fun _ hJunw => ?_)
  · dsimp only [LfkAtomUnwrapPost] at hx
    have hcurLt := hx.1; have hneg01 := hx.2.1; have hunw := hx.2.2
    obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt hcurLt
    refine wp_call_node_addr hAddr hdag hmIn0Cert rfl rfl
      (by dsimp only [Arg.val]; rw [hnbEq]; exact hcurLt) ?_; c0fg
    refine wp_load_nr_op_ar hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt)
      (congrArg (_ + ·) rfl) ?_; frecipe cclfk_ret0 hret0_m har2B; c0fg
    refine wp_load_nr_op_ar hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt)
      (congrArg (_ + ·) rfl) ?_; frecipe cclfk_ret0 hret0_m hneDtB
    refine lfk_nr_inline2_info hctx hcurLt hnr har2B hneDtB
      fun har2 ha0Lt ha1Lt ha0RawEq ha1RawEq hopRaw => ?_
    refine wp_load_nr_a0 hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt) rfl ?_
    c0fg; refine wp_load_nr_a1 hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt)
      (congrArg (_ + ·) rfl) ?_
    have ha0Raw : (rawNodeRec in0 cert curBv.toNat).a0.toNat = nr.a0.toNat := by rw [ha0RawEq]; rfl
    have hnp0 := hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)
    refine wp_call_node_spack hSpack (by dsimp only [Arg.val]; exact hdag)
      (by dsimp only [Arg.val]; exact hmIn0Cert)
      (by dsimp only [Arg.val]; rw [ha0Raw, hnbEq]; exact ha0Lt)
      (by dsimp only [Arg.val]; rw [ha0Raw]; exact hnp0.1) ?_
    have hsp0 : SortPackMatches (d.nodeSortExt nr.a0.toNat)
        (rawNodeSpack in0 cert (rawNodeRec in0 cert curBv.toNat).a0.toNat) := by
      rw [ha0Raw]; exact hnp0.2.2
    refine wp_join_grp_mem (fun _ => if arithSort = 0 then d.nodeSortExt nr.a0.toNat = .int
        else d.nodeSortExt nr.a0.toNat = .int ∨ d.nodeSortExt nr.a0.toNat = .real)
      (fun _ ha0SortOk => ?_) (fun _ hJsp => ?_)
    · refine lfk_join1_mem (fun iiBv => (iiBv = 1#32 ∧ d.nodeSortExt nr.a0.toNat = .int) ∨
          (iiBv = 0#32 ∧ arithSort ≠ 0 ∧ d.nodeSortExt nr.a0.toNat = .real))
        (fun iiBv hii => ?_) (fun _ hJii => ?_)
      · have hmHyp : (bytes st.cert_ptr cert ⋆ R_hyp ⋆
            (bytes st.in0_ptr in0 ⋆ bytes workPtr st.toBytes ⋆ ScrInit ⋆ F)) m := (by fperm hm)
        refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmHyp
          (by change 0 + 8 ≤ hypBs.length; exact hhLen8) ?_; c0fg
        refine wp_tern_i32 (wp_tern_i32 (wp_tern_i32 (wp_tern_i32 ?_)))
        let isIntAtom : Bool := iiBv == 1#32
        have ha0S : d.nodeSortExt nr.a0.toNat = if isIntAtom then .int else .real := by
          rcases hii with ⟨rfl, hI⟩ | ⟨rfl, _, hR⟩ <;> simp [isIntAtom, *]
        have has0_int : arithSort = 0 → isIntAtom = true := fun ha0 =>
          hii.elim (fun h => by simp [isIntAtom, h.1]) (fun h => absurd ha0 h.2.1)
        let effNeg : Bool := negBv != 0#64
        refine lfk_join3_mem (LfkAtomRelPost d nr isIntAtom effNeg)
          (fun relBv aBv bBv hy => ?_) (fun _ hJrel => ?_)
        · dsimp only [LfkAtomRelPost] at hy
          have haEq := hy.1; have hbEq := hy.2.1; have ha1S := hy.2.2.1; have hcmp := hy.2.2.2
          refine lfk_join1_mem (LfkAtomTightPost h isIntAtom relBv)
            (fun tightBv hy => ?_) (fun _ hJtight => ?_)
          · dsimp only [LfkAtomTightPost] at hy
            have ht01 := hy.1; have htight01 := hy.2.1; have htightOk := hy.2.2
            have hltOr : ∀ {x : BitVec 32},
                (UInt32.ofBitVec x = nr.a0 ∨ UInt32.ofBitVec x = nr.a1) →
                x.toNat < d.nNodes := fun {x} hx => hx.elim
              (fun h0 => by
                rw [show x.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ha0Lt)
              (fun h1 => by
                rw [show x.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ha1Lt)
            have haLt := hltOr haEq; have hbLt := hltOr hbEq
            refine lfk_join_eq_mem accB ?_ (fun _ hJab => ?_)
            · refine lfk_join1 (fun scaleBv mS => 1 ≤ scaleBv.toNat ∧ scaleBv.toNat < 0x04000000 ∧
                  (isIntAtom = true → scaleBv = 1#64) ∧ (arithSort = 0 → scaleBv = 1#64) ∧
                  (bytes st.in0_ptr in0 ⋆ bytes st.cert_ptr cert ⋆ bytes workPtr st.toBytes ⋆
                    R_hyp ⋆ region lcmScr lcmLen ⋆ F_lcm) mS)
                (fun scaleBv mS hy => ?_) (fun _ hJsc => ?_)
              · have hsc1 := hy.1; have hscHi := hy.2.1; have hscInt := hy.2.2.1
                have hscAs0 := hy.2.2.2.1; have hmS := hy.2.2.2.2
                refine lfk_join0_ex (fun (accZ : List (BitVec 64)) mlZ => accZ.length = nVars ∧
                    MatchAtomAccMem st.in0_ptr st.cert_ptr workPtr accB in0 cert st nVars remB accZ
                      R_hyp fMode F mlZ ∧ ∀ i < nVars, accZ.getD i 0#64 = 0#64)
                  (fun accZ mlZ hZ => ?_) (fun _ hJzi => ?_)
                · have haZL := hZ.1; have hmZ := hZ.2.1; have hzZ := hZ.2.2
                  let acc1 := if tightBv = 1#32 then accZ.set 0 1#64 else accZ
                  have hti := match_init_tight_eval (d := d) (vmapTids := vmapTids)
                    (arithSort := arithSort) hnvPos haZL hzZ ht01
                  have ha1L := hti.1; have hacc1B := hti.2.1; have hacc1Ev := hti.2.2
                  refine wp_join_grp (ts := []) (fun _ m1 => MatchAtomAccMem st.in0_ptr st.cert_ptr
                      workPtr accB in0 cert st nVars remB acc1 R_hyp fMode F m1)
                    (fun _ m1 hm1 => ?_) (fun _ hJt1 => ?_)
                  · c0fg
                    have hnv32 : nVars < 2 ^ 32 := Nat.lt_of_le_of_lt hnvLe (by decide)
                    have hpk := bv64_pack_nv_as_fm (nv := negAndSort >>> (32 : Nat))
                      (asBv := (negAndSort >>> (1 : Nat)) &&& 1#64) (fmBv := fmBv)
                      hnv32 hasLe hfmLe
                    have hnvsLo := hpk.1; have hnvsHi := hpk.2.1; have hnvsFm := hpk.2.2
                    have hfm0A : ∀ h0 : ((negAndSort >>> (32 : Nat) |||
                        ((negAndSort >>> (1 : Nat)) &&& 1#64) <<< (32 : Nat) |||
                        fmBv <<< (33 : Nat)) >>> 33 &&& 1#64) = 0#64,
                        fMode = none ∧ accB = scratchPtr ∧ scratchPtr.toNat ≥ workPtr.toNat ∧
                        scratchPtr.toNat + 8 * nVars + remB = workPtr.toNat + workLen.toNat := by
                      intro h0; rw [hnvsFm] at h0; have h := hfm0 h0
                      exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
                    have hfm1A : ∀ h1 : ((negAndSort >>> (32 : Nat) |||
                        ((negAndSort >>> (1 : Nat)) &&& 1#64) <<< (32 : Nat) |||
                        fmBv <<< (33 : Nat)) >>> 33 &&& 1#64) ≠ 0#64,
                        ∃ htCap htWs, fMode = some (scratchPtr, htCap, htWs) ∧
                        16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧
                        accB = scratchPtr + BitVec.ofNat 64 (1056 + 4 * htCap) ∧
                        scratchPtr.toNat ≥ workPtr.toNat ∧
                        scratchPtr.toNat + (1056 + 4 * htCap + 8 * nVars) + remB =
                          workPtr.toNat + workLen.toNat := by
                      intro h1; rw [hnvsFm] at h1; rcases hfm1 h1 with ⟨htC, htW, h⟩
                      exact ⟨htC, htW, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
                        h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
                    have mkSortOk : ∀ {xBv : BitVec 32},
                        (UInt32.ofBitVec xBv = nr.a0 ∨ UInt32.ofBitVec xBv = nr.a1) →
                        if arithSort = 0 then d.nodeSortExt xBv.toNat = .int
                        else d.nodeSortExt xBv.toNat = .int ∨ d.nodeSortExt xBv.toNat = .real := by
                      intro xBv hx
                      have hxS : d.nodeSortExt xBv.toNat = if isIntAtom then .int else .real :=
                        hx.elim
                          (fun h0 => by
                            rw [show xBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]
                            exact ha0S)
                          (fun h1 => by
                            rw [show xBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]
                            exact ha1S)
                      by_cases ha0 : arithSort = 0 <;> simp only [ha0, ↓reduceIte]
                      · rw [hxS, has0_int ha0]; rfl
                      · cases isIntAtom <;> simp [hxS]
                    let nvSortBv : BitVec 64 := ((negAndSort >>> (32 : Nat)) |||
                        (((negAndSort >>> (1 : Nat)) &&& 1#64) <<< (32 : Nat))) |||
                        (fmBv <<< (33 : Nat))
                    refine lfk_join1_ex (LfkAtomAcc1Post d st.in0_ptr st.cert_ptr workPtr accB in0
                        cert st nVars remB arithSort vmapTids acc1 scaleBv aBv R_hyp fMode F)
                      (fun ok1 acc2 m2 hy => ?_) (fun _ hJok1 => ?_)
                    · dsimp only [LfkAtomAcc1Post] at hy; rw [← hkMatchPostAcc1]
                      have hok1_01 := hy.1; have ha2L := hy.2.1; have hm2 := hy.2.2.1
                      have hok1Ok := hy.2.2.2
                      refine lfk_join1_ex (LfkAtomAcc2Post d st.in0_ptr st.cert_ptr workPtr accB
                          in0 cert st nVars remB arithSort tightBv.toNat vmapTids scaleBv aBv bBv h
                          R_hyp fMode F) (fun ok2 acc3 m3 hy => ?_) (fun _ hJok2 => ?_)
                      · dsimp only [LfkAtomAcc2Post] at hy
                        have hok2_01 := hy.1; have ha3L := hy.2.1; have hm3 := hy.2.2.1
                        have hok2Ok := hy.2.2.2
                        refine lfk_join0_ex2 (LfkAtomGcdPost d st.in0_ptr st.cert_ptr workPtr accB
                            in0 cert st nVars remB arithSort tightBv.toNat vmapTids isIntAtom
                            scaleBv ok2 aBv bBv h R_hyp fMode F)
                          (fun gBv acc3' m3' hG => ?_) (fun _ hJgn => ?_)
                        · dsimp only [LfkAtomGcdPost] at hG
                          have hg1 := hG.1; have hgInt := hG.2.2.1; have ha3'L := hG.2.2.2.2.1
                          have hm3' := hG.2.2.2.2.2.1; have hok3' := hG.2.2.2.2.2.2
                          have hntNat : (auxRd64 hypBs (0 : Val i64).toNat >>> (8 : Nat)).toNat =
                              h.terms.length := by
                            change (auxRd64 hypBs 0 >>> (8 : Nat)).toNat = _
                            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htermsLen]
                          refine lfk_join1_ex (LfkAtomHypPost d st.in0_ptr st.cert_ptr workPtr accB
                              in0 cert st nVars remB arithSort tightBv.toNat vmapTids scaleBv gBv
                              aBv bBv h R_hyp fMode F)
                            (fun ok3 accF mlF hy => ?_) (fun _ hJhyp => ?_)
                          · dsimp only [LfkAtomHypPost] at hy
                            have hok3_01 := hy.1; have haFL := hy.2.1; have hmF := hy.2.2.1
                            have hok3Ok := hy.2.2.2
                            have hscI := bv64_toInt_of_toNat_lt52 (x := scaleBv)
                              (Nat.lt_trans hscHi (by decide))
                            have hFinish : ok3 = 1#64 → (∀ i < nVars, accF.getD i 0#64 = 0#64) →
                                DagAtomImpliesLinHyp d arithSort vmapTids neg atomTid.toNat h := by
                              intro h1 hzV; have h3 := hok3Ok h1
                              exact match_atom_finish_holds (hscI.1.symm ▸ Int.ofNat_lt.mpr hsc1)
                                (Int.ofNat_lt.mpr hg1)
                                (fun hi => ⟨by rw [hscInt hi]; rfl, by rw [hgInt hi]; rfl⟩)
                                hnvPos hvmapLen haFL hzV h3.1 hunw hcurLt hnr har2 ha0S ha1S
                                has0_int haEq hbEq hcmp htight01 htightOk h3.2
                            frecipe step_match_lfk_cleanup
                          · refine wp_match_lfk_hyp_loop (F_rest := bytes st.in0_ptr in0 ⋆
                                bytes workPtr st.toBytes ⋆ region (accB + BitVec.ofNat 64 (8 *
                                  nVars)) remB ⋆ F) hAux64 hcertFit hhypCase
                              (by rw [htermsLen]; exact hhLenNt) hhypFitLen
                              (by rw [htermsLen]; exact htermsEq) hntNat hnvLe hvmapLen
                              (fun h0 => (hfm0 h0).1) (fun h1 => by
                                rcases hfm1 h1 with ⟨c, w, h⟩
                                exact ⟨c, w, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩)
                              hok2_01 ha3'L (match_mem_to_hyp hm3') hok3' fun ok3 mlF hok3 hF => by
                                rcases hF with ⟨accF, haFL, hmF, hok3Ok⟩
                                exact hJhyp ok3 accF mlF ⟨hok3, haFL, match_mem_of_hyp hmF, hok3Ok⟩
                        · frecipe step_match_lfk_gcd
                      · c0_hsplit_nobound
                        · have hok1 := hok1Ok hc
                          refine lfk_join1_ex (LfkAtomAcc2Post d st.in0_ptr st.cert_ptr workPtr
                              accB in0 cert st nVars remB arithSort tightBv.toNat vmapTids scaleBv
                              aBv bBv h R_hyp fMode F) (fun ok2 acc3 m3 h3 => by
                                c0fg; exact hJok2 ok2 acc3 m3 h3) (fun _ hJok2i => ?_)
                          c0fg; refine wp_call_lin_accum hAcc hctx hwFit hstEq (nvS := nvSortBv)
                            rfl rfl (by dsimp only [Arg.val, nvSortBv, fmBv]; rfl) rfl
                            hnvsLo hnvsHi hnvPos hnvLe hasLe hbLt (mkSortOk hbEq) hvmPtr hvmBnd
                            ha2L hok1.1 hfm0A hfm1A hm2 fun rb acc3 m3 hrb01 ha3L hm3 hrbOk => ?_
                          have hscI := bv64_toInt_of_toNat_lt52 (x := scaleBv)
                            (Nat.lt_trans hscHi (by decide))
                          frecipe cclfk_ret0 (hJok2i 0#64 acc3 m3 ⟨Or.inl rfl, ha3L, hm3,
                            fun h => absurd h (by decide)⟩) hrbNe
                          have hrb := hrbOk (hrb01.resolve_left hrbNe)
                          c0fg; exact hJok2i ok1 acc3 m3 ⟨hok1_01, ha3L, hm3, fun _ =>
                            ⟨hrb.1, match_accum2_close hscAs0 (by rw [hscI.1, hscI.2])
                              hacc1Ev hok1.2 hrb.2⟩⟩
                        · have hok1_0 : ok1 = 0#64 := hok1_01.resolve_right hc
                          c0fg; exact hJok2 ok1 acc2 m2 ⟨hok1_01, ha2L, hm2,
                            fun h => absurd (hok1_0.symm.trans h) (by decide)⟩
                    · refine wp_call_lin_accum hAcc hctx hwFit hstEq (nvS := nvSortBv)
                        rfl rfl (by dsimp only [Arg.val, nvSortBv, fmBv]; rfl) rfl
                        hnvsLo hnvsHi hnvPos hnvLe hasLe haLt (mkSortOk haEq) hvmPtr hvmBnd
                        ha1L hacc1B hfm0A hfm1A hm1 fun ra acc2 m2 hra01 ha2L hm2 hraOk => ?_
                      frecipe cclfk_ret0 (hJok1 0#64 acc2 m2 ⟨Or.inl rfl, ha2L, hm2,
                        fun h => absurd h (by decide)⟩) hraNe
                      c0fg; exact hJok1 1#64 acc2 m2 ⟨Or.inr rfl, ha2L, hm2, fun _ =>
                        hraOk (hra01.resolve_left hraNe)⟩
                  · c0_hsplit_nobound
                    · have ht1 : tightBv = 1#32 := hc
                      c0fg; refine wp_store_acc64 accB 0 (haZL.symm ▸ hnvPos)
                        (match_mem_focus_arr.mp hmZ) (by dsimp only [Arg.val]; simp)
                        fun m1 hm1 => ?_; dsimp only [Arg.val] at hm1
                      change (array (t := i64) accB (accZ.set 0 1#64) ⋆ _) m1 at hm1
                      have hm1' : (MatchFastF fMode (accZ.set 0 1#64) F ⋆ (bytes st.in0_ptr in0 ⋆
                          bytes st.cert_ptr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
                          array (t := i64) accB (accZ.set 0 1#64) ⋆
                          region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) m1 :=
                        mfast_set0 (by fperm hm1)
                      c0fg; exact hJt1 () m1 (by
                        dsimp only [acc1]; simp only [ht1, ↓reduceIte]
                        fperm [MatchAtomAccMem] hm1')
                    · have htNe1 : tightBv ≠ 1#32 := hc
                      c0fg; exact hJt1 () mlZ (by
                        dsimp only [acc1]; simp only [htNe1, ↓reduceIte]; exact hmZ)
                · rw [← hkMatchZero]; c0_hsplit_nobound
                  · have h0 := hfm0 hc; have hscrMin := h0.2.2.2.2.2.2.2.2.1
                    have hscrFit : scratchPtr.toNat + scrLen < 2 ^ 64 :=
                      h0.2.2.2.2.2.2.2.2.2.1.symm ▸ hwFit
                    have hmS0 : (bytes st.in0_ptr in0 ⋆ bytes st.cert_ptr cert ⋆
                        bytes workPtr st.toBytes ⋆ R_hyp ⋆ region scratchPtr scrLen ⋆ F) mS := by
                      rw [← h0.2.2.1, ← h0.2.2.2.1, ← h0.2.2.2.2.2.2.1]; exact hmS
                    obtain ⟨accWs0, ha0L, hmAcc0⟩ := match_mem_of_reg hscrMin hscrFit hmS0
                    have hnv8Lt64 : 8 * nVars < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnvLe) (by decide)
                    have hnvLt64 : nVars < 2 ^ 64 := Nat.lt_of_le_of_lt hnvLe (by decide)
                    refine lfk_loop1 (fun v ml => v.toNat ≤ nVars ∧ ∃ accZ : List (BitVec 64),
                        accZ.length = nVars ∧ MatchAtomAccMem st.in0_ptr st.cert_ptr workPtr accB
                          in0 cert st nVars (scrLen - 8 * nVars) accZ R_hyp none F ml ∧
                        ∀ i < v.toNat, accZ.getD i 0#64 = 0#64) (fun v => nVars - v.toNat)
                      (fun _ hJv0 => by c0fg; exact hJv0 0#64 mS ⟨Nat.zero_le _, accWs0, ha0L,
                        h0.2.1.symm ▸ hmAcc0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
                      (fun _ v mlZ hz ihZ => ?_)
                    have hvLe := hz.1; rcases hz.2 with ⟨accZ, hAZ⟩
                    have haZL := hAZ.1; have hmZ := hAZ.2.1; have hzZ := hAZ.2.2
                    c0_hsplit_nobound
                    · have hvLt : v.toNat < nVars := hc
                      have hv8Lt64 : 8 * v.toNat < 2 ^ 64 :=
                        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hvLt (by decide)) hnv8Lt64
                      c0fg; refine wp_store_acc64 accB v.toNat (haZL.symm ▸ hvLt)
                        (match_mem_focus_arr.mp hmZ) (by dsimp only [Arg.val]; rw
                          [cpc_bv64_mul8_eq_ofNat hv8Lt64]) fun m1 hm1 => ?_
                      dsimp only [Arg.val] at hm1
                      change (array (t := i64) accB (accZ.set v.toNat 0#64) ⋆ _) m1 at hm1; c0fg
                      have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 :=
                        cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hvLt) hnvLt64)
                      refine ihZ (v + (1 : Val i64)) m1 (by rw [hv1]; exact lfk_sub_lt_succ hvLt)
                        ⟨hv1.symm ▸ Nat.succ_le_of_lt hvLt, accZ.set v.toNat 0#64,
                         by rw [List.length_set]; exact haZL, match_mem_focus_arr.mpr hm1,
                         fun i hi => ?_⟩
                      rw [hv1] at hi; by_cases hie : i = v.toNat
                      · subst hie; exact gd_eq_m2 _ _ _ _ (haZL.symm ▸ hvLt)
                      · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]
                        exact hzZ i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hie)
                    · have hvEq : v.toNat = nVars := Nat.le_antisymm hvLe (Nat.le_of_not_lt hc)
                      rw [hvEq] at hzZ; c0fg; exact hJzi accZ mlZ ⟨haZL, by
                        rw [h0.1, h0.2.2.2.2.1]; exact hmZ, hzZ⟩
                  · rcases hfm1 hc with ⟨htCap, htWs, h1⟩
                    rcases h1.2.2.2.2.2.2.2.2.2.2 with ⟨dirty0, acc0, h2⟩
                    c0fg; exact hJzi acc0 mS ⟨h2.2.1, (h2.2.2.2.2 mS hmS).1, h2.2.2.1⟩
              · rw [← hkMatchScale]
                exact wp_match_lfk_scale hLcm hGcd64 hctx hwFit hstEq hnvPos hnvLe haLt hbLt
                  hvmPtr hvmBnd hLcmScr hlcmGe hlcmEnd hmLcm hret0_lcm hJsc
            · frecipe step_match_lfk_accb
          · frecipe step_match_lfk_tight
        · rw [← hkMatchRel]; frecipe step_match_lfk_rel
      · frecipe step_match_lfk_ii
    · frecipe step_match_lfk_sp
  · frecipe step_match_lfk_unwrap
#assert_std3 cpc_match_lfk_atom_wp

/-- All 24 functions of `cpc_sub_cc_lfk_fns` satisfy `subCcLfkSpecs` (`<= std3`). -/
public theorem cpcSubCcLfk_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hExt : Γ.Sat extSpecs) (hV : Γ.Sat specs) (hR : Γ.Sat rulesSpecs) (hC : Γ.Sat subCcLfkSpecs) :
    TableImpl Γ cpc_sub_cc_lfk_fns subCcLfkSpecs :=
  let o {f S} := @SpecEntry.Impl.of Γ f S
  ⟨o (cpc_aux_rd32_wp Γ (has_cpc_rd_u8 hV)), o (cpc_aux_rd64_wp Γ (has_cpc_aux_rd32 hC)),
   o (cpc_cert_aux_off_wp Γ), o (cpc_node_lit_base_wp Γ), o (cpc_node_lit_bound_wp Γ),
   o (cpc_sym_addr_wp Γ), o (cpc_eq_matches_wp Γ (has_cpc_node_addr hV)),
   o (cpc_lit_justifies_eq_wp Γ (has_cpc_unwrap_not hR) (has_cpc_eq_matches hC)),
   o (cpc_justify_eq_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)
     (has_cpc_lit_justifies_eq hC)),
   o (cpc_check_sub_cc_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)
     (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC) (has_cpc_sym_addr hC)
     (has_cpc_justify_eq hC) (has_cc_solve_bytes hAgree)),
   o (cpc_lin_mul_i64_wp Γ), o (cpc_lin_read_const_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_lit_base hC) (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   o (cpc_lin_scale_const_wp Γ (has_cpc_lin_read_const hC) (has_cpc_lin_mul_i64 hC)
     (has_cpc_node_addr hV) (has_cpc_node_lit_base hC) (has_cpc_node_lit_bound hC)
     (has_cpc_rd_u64 hV)),
   o (cpc_lin_const_den_wp Γ (has_cpc_lin_read_const hC) (has_cpc_node_addr hV)
     (has_cpc_node_lit_base hC) (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   o (cpc_lin_expr_lcm_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_gcd64 hExt) (has_cpc_lin_const_den hC)
     (has_cpc_node_addr hV) (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)),
   o (cpc_lin_accum_expr_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_node_addr hV) (has_cpc_node_spack hV)
     (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV) (has_cpc_lin_scale_const hC)),
   o (cpc_match_lfk_atom_wp Γ (has_cpc_unwrap_not hR) (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_aux_rd64 hC) (has_cpc_lin_expr_lcm hC) (has_cpc_gcd64 hExt)
     (has_cpc_lin_accum_expr hC)),
   o (cpc_justify_lfk_hyp_wp Γ (has_cpc_aux_rd64 hC) (has_cpc_rd_u32 hV)
     (has_cpc_match_lfk_atom hC) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)),
   o (cpc_validate_vmap_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_node_spack hV)),
   o (cpc_check_ord_edges_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)
     (has_cpc_justify_lfk_hyp hC)),
   o (cpc_check_sub_lfk_wp Γ hAgree (has_cpc_cert_aux_off hC) (has_cpc_rd_u32 hV)
     (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC) (has_cpc_validate_vmap hC)
     (has_cpc_justify_lfk_hyp hC) (has_cpc_check_ord_edges hC)),
   o (cpc_match_bb_path_bound_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)),
   o (cpc_check_bb_leaf_wp Γ (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)
     (has_cpc_validate_vmap hC) (has_cpc_justify_lfk_hyp hC) (has_cpc_match_bb_path_bound hC)
     (has_lfk_check_bytes hAgree)),
   o (cpc_check_sub_lia_bb_wp Γ (has_cpc_rd_u32 hV) (has_cpc_rd_u64 hV) (has_cpc_node_spack hV)
     (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC) (has_cpc_check_bb_leaf hC)), trivial⟩

#assert_std3 cpcSubCcLfk_tableImpl
#assert_std3 cpc_check_sub_cc_wp
#assert_std3 cpc_check_sub_lfk_wp
#assert_std3 cpc_check_sub_lia_bb_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
