/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanonHelpers
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQBin
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly_q`: Canonicalisation Phase 5 Sub-Lemmas (`36`)

Phase 5 branch WP sub-lemmas (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for
`fmpz_mpoly_q_canonicalise`: exact divisibility (`pn/pd`, `pd/pn`) and univariate PRS GCD
cancellation.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_ld32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (h : loadVal m i32 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨hok, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨hok, hk⟩

private theorem wp_st32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 32} {k : Expr Val Cont rs}
    (hok : storeOk m i32 p) (hk : wp Γ Q X k (storeMem m i32 p v)) :
    wp Γ Q X (.store (t := i32) (Arg.var v) (Arg.var p) k) m := ⟨hok, hk⟩

private theorem qc_bv_add1_lt {i : BitVec 64} {n : Nat}
    (hlt : i.toNat < n) (hn : n < 2 ^ 56) : (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hlt) (Nat.lt_trans (Nat.succ_lt_succ hn)
      (by decide)))]

private theorem mpolyAtCap_wd_mono {s1 s2 : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {m : Mem 64} (hExt : s1.Extends s2)
    (h : WithDom (FmpzMpolyAtCap s1 p P al) d m) : WithDom (FmpzMpolyAtCap s2 p P al) d m :=
  ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩

private theorem qc_scale_step_denotes {stS stS1 : PoolState} {csS : List (BitVec 64)}
    {ts : List MpolyTerm} {k : Int} {i : Nat} {sc : BitVec 64}
    (hExt : stS.Extends stS1) (hcsLen : csS.length = ts.length) (hiLt : i < ts.length)
    (hdPre : BigIntListDenotes stS (csS.take i) ((ts.take i).map fun t => k * t.coeff))
    (hdPost : BigIntListDenotes stS (csS.drop i) ((ts.drop i).map (·.coeff)))
    (hdsc : BigInt.Denotes stS1 sc (k * (ts[i]'hiLt).coeff)) :
    BigIntListDenotes stS1 ((csS.set i sc).take (i + 1))
      ((ts.take (i + 1)).map fun t => k * t.coeff) ∧
    BigIntListDenotes stS1 ((csS.set i sc).drop (i + 1))
      ((ts.drop (i + 1)).map (·.coeff)) := by
  have hiLtCs : i < csS.length := hcsLen.symm ▸ hiLt
  constructor
  · have htake : (csS.set i sc).take i = csS.take i := by
      apply List.ext_getElem (by simp); intro j hj _
      simp only [List.length_take, List.length_set] at hj
      simp [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)))]
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hiLtCs),
      List.getElem_set_self, htake, List.take_succ_eq_append_getElem hiLt, List.map_append,
      List.map_cons, List.map_nil]
    exact BigIntListDenotes.append (BigIntListDenotes.mono hExt hdPre) ⟨hdsc, trivial⟩
  · have hdrop : (csS.set i sc).drop (i + 1) = csS.drop (i + 1) := by
      apply List.ext_getElem (by simp); intro j _ _
      simp [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_add_right _ _)))]
    rw [hdrop]
    have h1 := BigIntListDenotes.mono hExt hdPost
    rw [List.drop_eq_getElem_cons hiLtCs, List.drop_eq_getElem_cons hiLt, List.map_cons] at h1
    exact h1.2

public section

theorem sep_emp_intro_qc {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : (emp ⋆ P) m := by
  rw [emp_sep]; exact h

theorem fmpzMpolyAtCap_withDom_to_bufAt {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R) m) :
    ∃ cs es, cs.length = al ∧
      (WithDom (FmpzMpolyBufAt p P.nvars P.terms.length cs es) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ma, mb, hua, hda, ⟨ha, hdom⟩, hb⟩
  obtain ⟨cs, es, hcl, hbuf⟩ := fmpzMpolyRawAtCap_to_bufAt ha.2
  exact ⟨cs, es, hcl, sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hbuf, hdom⟩, hb⟩⟩

theorem fmpzMpolyBufAt_to_slotCap {p : BitVec 64} {nv n al : Nat}
    {cs : List (BitVec 64)} {es : List (BitVec 32)} {m : Mem 64}
    (hcl : cs.length = al) (hb : FmpzMpolyBufAt p nv n cs es m) :
    FmpzMpolySlotCap p al m := by
  rcases hb with ⟨cPtr, ePtr, hle, hlt, hnv, hes, hm⟩
  subst hcl
  exact ⟨cPtr, ePtr, BitVec.ofNat 64 nv, n, cs, es, hle, rfl, hlt,
    by rw [hes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv], hm⟩

theorem fmpzMpolySetSpec_merge {arenaPtr resPtr aPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ar : ArenaState} {A : FmpzMpoly} {nvRes allocRes allocA : Nat}
    {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆
      FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (ar' : ArenaState) (allocRes' : Nat) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        ((resPtr = aPtr ∨ (nvRes = A.nvars ∧ A.terms.length ≤ allocRes)) →
          rc = 1#64 ∧ ar' = ar ∧ dRes' = dRes ∧ allocRes' = allocRes) →
        ((rc = 1#64 ∧ (FlintArenaAt arenaPtr ar' ⋆
            FmpzMpolyUnaryCapPost st resPtr aPtr A A allocRes' allocA dRes' dA ⋆ R) m') ∨
         (rc = 0#64 ∧ (FlintArenaAt arenaPtr ar' ⋆
            FmpzMpolyUnaryCapFail st resPtr aPtr A allocRes' allocA dRes' dA ⋆ R) m')) →
        Q (rc, ()) m') :
    fmpzMpolySetSpec (arenaPtr, resPtr, aPtr, ()) m Q X :=
  ⟨st, ar, A, nvRes, allocRes, allocA, dRes, dA, R, hwfSt, hwfAr, hm,
    fun rc ar' al' d' m' hrc hwf' hExt' hCons' hNoR =>
      ⟨fun h1 hm' => h1 ▸ hQ rc ar' al' d' m' hrc hwf' hExt' hCons' hNoR (Or.inl ⟨h1, hm'⟩),
       fun h0 hm' => h0 ▸ hQ rc ar' al' d' m' hrc hwf' hExt' hCons' hNoR (Or.inr ⟨h0, hm'⟩)⟩⟩

theorem fmpzMpolyFitLengthSpec_merge {arenaPtr pPtr len : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {ar : ArenaState} {nv n : Nat} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {dOld : BitVec 64 → Prop} {R : Mem 64 → Prop}
    (hwfAr : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzMpolyBufAt pPtr nv n cs es) dOld ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (ar' : ArenaState) (cs' : List (BitVec 64)) (es' : List (BitVec 32))
        (dNew : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOld dNew →
        (len.toNat ≤ cs.length → rc = 1#64 ∧ ar' = ar ∧ dNew = dOld ∧ cs' = cs ∧ es' = es) →
        ((rc = 1#64 ∧ cs.length ≤ cs'.length ∧ len.toNat ≤ cs'.length ∧
            cs'.take n = cs.take n ∧ es'.take (n * nv) = es.take (n * nv) ∧
            (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyBufAt pPtr nv n cs' es') dNew ⋆ R) m') ∨
         (rc = 0#64 ∧ dNew = dOld ∧
            (FlintArenaAt arenaPtr ar' ⋆ WithDom (FmpzMpolyBufAt pPtr nv n cs es) dOld ⋆ R) m')) →
        Q (rc, ()) m') :
    fmpzMpolyFitLengthSpec (arenaPtr, pPtr, len, ()) m Q X :=
  ⟨ar, nv, n, cs, es, dOld, R, hwfAr, hm,
    fun rc ar' cs' es' d' m' hrc hwf' hExt' hCons' hNoR =>
      ⟨fun h1 h1a h1b h1c h1d hm' => h1 ▸ hQ rc ar' cs' es' d' m' hrc hwf' hExt' hCons' hNoR
          (Or.inl ⟨h1, h1a, h1b, h1c, h1d, hm'⟩),
       fun h0 hdEq hm' => h0 ▸ hQ rc ar' cs' es' d' m' hrc hwf' hExt' hCons' hNoR
          (Or.inr ⟨h0, hdEq, hm'⟩)⟩⟩

noncomputable abbrev qcELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | _ => .hlt

noncomputable abbrev qcELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | _ => .hlt

noncomputable abbrev qcECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | _ => .hlt

noncomputable abbrev qcEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | _ => .hlt

noncomputable abbrev qcEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | _ => .hlt

noncomputable abbrev qcEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | _ => .hlt

noncomputable abbrev qcEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | _ => .hlt

noncomputable abbrev qcEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | _ => .hlt

noncomputable abbrev qcEGrp2Body (J : Cont [i64, i64]) (a b : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, b, ())
  | _ => .hlt

noncomputable abbrev qcAfterPhase2 (ctx xPtr arena pool nv rn rd : Val i64) : Expr Val Cont [i64] :=
  fmpz_mpoly_q_canonicalise.body Val Cont (ctx, xPtr, ())
    |> qcELet0 |> qcELoad64 0#64 |> qcELet0 |> qcEElse
    |> qcELet0 |> qcELoad64 0#64 |> qcELet0 |> qcELoad64 0#64 |> qcELet0 |> qcEElse
    |> qcELet0 |> qcELoad64 arena |> qcELoad64 pool |> qcELet0 |> qcELoad64 nv
    |> qcELet0 |> qcELoad64 0#64 |> qcELet0 |> qcEElse
    |> qcEGrp0Body (fun _ _ => True)
    |> qcECall64 0#64 |> qcELet0 |> qcECall64 0#64
    |> qcELet0 |> qcEElse |> qcELet0 |> qcEElse
    |> qcECall64 0#64 |> qcELet0 |> qcEElse
    |> qcEGrp2Body (fun _ _ => True) rn rd

noncomputable abbrev qcPhase3Expr (xPtr nv : Val i64) (Jsh : Cont []) : Expr Val Cont [i64] :=
  qcAfterPhase2 0#64 xPtr 0#64 0#64 nv 0#64 0#64 |> qcEGrp0Entry Jsh

noncomputable abbrev qcPhase45Expr (ctx xPtr arena pool nv rn rd : Val i64) : Expr Val Cont [i64] :=
  qcAfterPhase2 ctx xPtr arena pool nv rn rd |> qcEGrp0Body (fun _ _ => True)

noncomputable abbrev qcAtDiv1 (ctx xPtr arena pool nv rn rd savedTop pn pd qPtr : Val i64) :
    Expr Val Cont [i64] :=
  qcPhase45Expr ctx xPtr arena pool nv rn rd
    |> qcELet0 |> qcECall64 0#64 |> qcELet0 |> qcEElse
    |> qcEGrp0Body (fun _ _ => True)
    |> qcELet0 |> qcELoad64 savedTop
    |> qcELet0 |> qcELoad64 0#64 |> qcECall64 pn
    |> qcELet0 |> qcELoad64 0#64 |> qcECall64 pd
    |> qcELet0 |> qcELoad64 0#64 |> qcELet0 |> qcELoad64 0#64 |> qcELet0 |> qcECall64 qPtr
    |> qcEGrp0Entry (fun _ _ => True)
    |> qcELet0 |> qcEElse |> qcELet0 |> qcEElse |> qcELet0 |> qcEElse
    |> qcECall64 1#64 |> qcELet0 |> qcEElse
    |> qcELet0 |> qcECall64 1#64 |> qcELet0 |> qcEElse
    |> qcECall64 1#64 |> qcELet0 |> qcEElse
    |> qcECall64 1#64 |> qcELet0 |> qcEElse

noncomputable abbrev qcBranch5aExpr (xPtr arena pool nv rn rd savedTop qPtr : Val i64) :
    Expr Val Cont [i64] :=
  qcAtDiv1 0#64 xPtr arena pool nv rn rd savedTop 0#64 0#64 qPtr
    |> qcECall64 1#64 |> qcELet0 |> qcEThen

noncomputable abbrev qcBranch5aWriteExpr (xPtr arena nv rd savedTop qPtr : Val i64) :
    Expr Val Cont [i64] :=
  qcBranch5aExpr xPtr arena 0#64 nv 0#64 rd savedTop qPtr
    |> qcEGrp1Body (fun _ _ => True) 0#64 |> qcEGrp0Body (fun _ _ => True)

noncomputable abbrev qcBranch5bExpr (ctx xPtr arena pool nv rn rd savedTop qPtr : Val i64) :
    Expr Val Cont [i64] :=
  qcAtDiv1 ctx xPtr arena pool nv rn rd savedTop 0#64 0#64 qPtr
    |> qcECall64 0#64 |> qcELet0 |> qcEElse
    |> qcECall64 1#64 |> qcELet0 |> qcEThen

noncomputable abbrev qcBranch5bWriteExpr (ctx xPtr arena pool nv rn savedTop qPtr : Val i64) :
    Expr Val Cont [i64] :=
  qcBranch5bExpr ctx xPtr arena pool nv rn 0#64 savedTop qPtr
    |> qcEGrp1Body (fun _ _ => True) 0#64 |> qcEGrp0Body (fun _ _ => True)

noncomputable abbrev qcBranch5cExpr (ctx xPtr arena pool nv savedTop : Val i64) (Jft : Cont []) :
    Expr Val Cont [i64] :=
  qcAtDiv1 ctx xPtr arena pool nv 0#64 0#64 savedTop 0#64 0#64 0#64
    |> qcECall64 0#64 |> qcELet0 |> qcEElse
    |> qcECall64 0#64 |> qcELet0 |> qcEElse
    |> qcEGrp0Entry Jft

noncomputable abbrev qcBranch5cWriteExpr (ctx xPtr arena pool savedTop qnPtr qdPtr : Val i64) :
    Expr Val Cont [i64] :=
  qcBranch5cExpr ctx xPtr arena pool 1#64 savedTop (fun _ _ => True)
    |> qcELet0 |> qcEThen
    |> qcELet0 |> qcELoad64 0#64 |> qcECall64 0#64
    |> qcELet0 |> qcELoad64 0#64 |> qcECall64 qnPtr
    |> qcELet0 |> qcELoad64 0#64 |> qcECall64 qdPtr
    |> qcEGrp0Entry (fun _ _ => True)
    |> qcELet0 |> qcEThen |> qcELet0 |> qcEThen |> qcELet0 |> qcEThen
    |> qcELet0 |> qcECall64 1#64 |> qcELet0 |> qcEThen
    |> qcEGrp0Entry (fun _ _ => True)
    |> qcECall64 0#64 |> qcELet0 |> qcEThen
    |> qcECall64 1#64 |> qcELet0 |> qcEThen
    |> qcELet0 |> qcECall64 1#64 |> qcELet0 |> qcEThen

theorem q_canon_rew_fail {ctx pool arena xPtr : BitVec 64}
    {st stF : PoolState} {ar arF' : ArenaState} {alNF alDF : Nat}
    {dN dD dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hwfAr : ar.Wf) (hwfF : stF.Wf) (hExtF : st.Extends stF) (hwfArF : arF'.Wf)
    (hExtArF : ar.clearRetired.Extends arF')
    (hConsF : ar.clearRetired.Conserves arF' (fun _ => False) dDead)
    (hmF : (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
      WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
      WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hcov : ∀ k, (dDead k ∨ arF'.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF'.top - ar.top) k := by
    intro k; have hc := hConsF k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := arF') (m := mF) hwfArF hExtArF.1 hExtArF.2.1 hExtArF.2.2.1 hcov (by fperm hmF)
  exact ⟨hstTop, hFailNow stF ar alNF alDF dN dD _ hwfF hExtF hwfAr
    (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _) (by fperm hmRel)⟩

theorem q_canon_rew_ok {ctx pool arena xPtr : BitVec 64}
    {st stF : PoolState} {ar arF' : ArenaState} {X0 XF : FmpzMpolyQ} {alN alD : Nat}
    {dN dD dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hwfAr : ar.Wf) (hwfF : stF.Wf) (hExtF : st.Extends stF) (hwfArF : arF'.Wf)
    (hExtArF : ar.clearRetired.Extends arF')
    (hCanF : mpolyQIsCanonical XF) (hEqF : mpolyQEquiv XF X0)
    (hConsF : ar.clearRetired.Conserves arF' (fun _ => False) dDead)
    (hmF : (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
      WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
      WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → mpolyQEquiv XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hcov : ∀ k, (dDead k ∨ arF'.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF'.top - ar.top) k := by
    intro k; have hc := hConsF k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := arF') (m := mF) hwfArF hExtArF.1 hExtArF.2.1 hExtArF.2.2.1 hcov (by fperm hmF)
  exact ⟨hstTop, hOkNow stF ar XF alN alD dN dD _ hwfF hExtF hwfAr
    (ArenaState.Extends.refl ar) hCanF hEqF (ArenaState.Conserves.refl ar _)
      (by fperm hmRel)⟩

private theorem q_canon_absorb_temps {arena qPtr pn pd : BitVec 64}
    {ar ar7 arM : ArenaState} {stF : PoolState} {Q2sc PN PD : FmpzMpoly}
    {alQ7 alPn4 alPd5 : Nat} {dN dD dNM dDM dQ7 dPn4 dPd5 : BitVec 64 → Prop}
    {R' : Mem 64 → Prop} {m : Mem 64}
    (hwfM : arM.Wf) (hExt07a : ar.clearRetired.Extends ar7) (hExt7M : ar7.Extends arM)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False)
      (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k))
    (hCons7M : ar7.Conserves arM (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k))
    (hm : (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
      WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
      WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆
      WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆ R') m) :
    let arF := (arM.retire ar.retired).retire (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k)
    arF.Wf ∧ ar.Extends arF ∧
    ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k) ∧
    (FlintArenaAt arena arF ⋆ R') m := by
  have h5 := memDom_merge3_wd (by fperm hm :
    (WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
     WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆
     WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆ _) m)
  have hA1 := arena_absorb_memDom (by fperm h5 :
    (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆ _) m)
  have hA2 := arena_absorb_memDom (by fperm hA1 :
    (FlintArenaAt arena _ ⋆ MemDom (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k) ⋆ _) m)
  have hExt0M := ArenaState.Extends.trans hExt07a hExt7M
  exact ⟨ArenaState.Wf.retire (ArenaState.Wf.retire hwfM),
    ⟨hExt0M.1, hExt0M.2.1, hExt0M.2.2.1, fun _ hr => Or.inl (Or.inr hr)⟩,
    arena_conserves_qcanon_step2 hExt07a hExt7M hwfM hCons07a hCons7M,
    by fperm hA2⟩

private theorem q_canon_exp_zero_spec {eN8 nvBv : BitVec 64} {nv : Nat}
    {esN8 : List (BitVec 32)} {R' : Mem 64 → Prop} {m : Mem 64} {Q' : Post []} {X : XPost}
    (hnvBv : nvBv.toNat = nv) (h1e : nv ≤ esN8.length)
    (hm : (array (t := i32) eN8 esN8 ⋆ R') m)
    (hCont : ∀ m17, (array (t := i32) eN8 (List.replicate nv 0#32 ++ esN8.drop nv) ⋆ R') m17 →
      Q' () m17) :
    mpolyExpZeroSpec (eN8, nvBv, ()) m Q' X := by
  have hsp := array32_slice_focus (a := eN8) (xs := esN8) (off := 0) (len := nv)
    (by rw [Nat.zero_add]; exact h1e)
  simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_zero] at hsp
  rw [array_nil (t := i32), emp_sep] at hsp
  have hmF := hm; rw [hsp] at hmF
  refine ⟨esN8.take nv, _, by rw [List.length_take_of_le h1e, hnvBv], by fperm hmF, ?_⟩
  intro m17 hm17
  have hrep := array32_slice_repack (a := eN8) (xs := esN8)
    (ys := List.replicate nv 0#32) (off := 0) (len := nv)
    (by rw [Nat.zero_add]; exact h1e) (by simp)
  simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero, List.nil_append] at hrep
  rw [array_nil (t := i32), emp_sep] at hrep
  exact hCont m17 (by rw [← hrep]; rw [hnvBv] at hm17; fperm hm17)

set_option maxRecDepth 2048 in
private theorem q_canon_branch5a_write_wp (Rel : FmpzMpolyQ → FmpzMpolyQ → Prop)
    {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    {ctx pool arena xPtr pn pd qPtr rd : Val i64}
    {st st5 st8 stS : PoolState} {ar ar6 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q1 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ6 : Nat}
    {dN dD dPn4 dPd5 dQ6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mSc : Mem 64}
    (_hwfSt : st.Wf) (_hwfAr : ar.Wf) (_hX0nv : X0.num.nvars = X0.den.nvars)
    (_hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (_hX3ne : X3.num.terms ≠ []) (_hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrd : BigInt.Denotes st5 rd rdVal) (hQ1nv : Q1.nvars = X3.num.nvars)
    (hQ1LenNat : (BitVec.ofNat 64 Q1.terms.length).toNat = Q1.terms.length)
    (hLenEq : (mpolyScaleSpec rnVal Q1).terms.length = Q1.terms.length)
    (hNvEq : (mpolyScaleSpec rnVal Q1).nvars = Q1.nvars)
    (hCan5a : mpolyQIsCanonical ⟨mpolyScaleSpec rnVal Q1, mpolyConst X3.num.nvars rdVal⟩)
    (hEqFin : Rel ⟨mpolyScaleSpec rnVal Q1, mpolyConst X3.num.nvars rdVal⟩ X0)
    (hwfS : stS.Wf) (hExt08 : st.Extends st8) (hExt8S : st8.Extends stS)
    (hwf6a : ar6.Wf) (hExt06a : ar.clearRetired.Extends ar6)
    (hCons06a : ar.clearRetired.Conserves ar6 (fun _ => False) (fun k => dQ6 k ∨ dPd5 k ∨ dPn4 k))
    (halNNat : (BitVec.ofNat 64 alN).toNat = alN)
    (halDNat : (BitVec.ofNat 64 alD).toNat = alD)
    (hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN))
    (hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD))
    (hldLQ' : loadVal mSc i64 (qPtr + 16#64) =
      some (BitVec.ofNat 64 (mpolyScaleSpec rnVal Q1).terms.length))
    (hQscPack : (WithDom (FmpzMpolyAtCap stS qPtr (mpolyScaleSpec rnVal Q1) alQ6) dQ6 ⋆
      (FlintArenaAt arena ar6 ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
       WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
       WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
       WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R)) mSc)
    (hExt57 : st5.Extends st8)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5aWriteExpr xPtr arena (BitVec.ofNat 64 X0.num.nvars) rd
      (BitVec.ofNat 64 ar.top) qPtr) mSc := by
  let Q1sc := mpolyScaleSpec rnVal Q1
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt0S := PoolState.Extends.trans hExt08 hExt8S
  have hExt5S := PoolState.Extends.trans hExt57 hExt8S
  dsimp only [qcBranch5aWriteExpr, qcBranch5aExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp1Body, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fjoin_vars (inv := fun hadRoom mR =>
    mR = mSc ∧ (hadRoom = 0#64 ∨ hadRoom = 1#64) ∧
    (hadRoom = 1#64 → Q1sc.terms.length ≤ alN ∧ 1 ≤ alD))
  · rintro ⟨hmREq, hhr01, hhr1⟩; rcases hmREq.symm with rfl
    -- Call fmpz_mpoly_set(arena, &x->num, q)
    have hNeXQ : xPtr ≠ qPtr :=
      fmpzMpolyAtCap_withDom_disj_ne (m := mSc) (by fperm hQscPack)
    have hXNSl := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
      (by fperm hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc)
    have hPreSetN := fmpzMpolyUnaryCapPre_disj_q hNeXQ (by fperm hXNSl :
      (WithDom (FmpzMpolySlotCapNv xPtr X3.num.nvars alN) dN ⋆
       WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆ _) mSc)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine fmpzMpolySetSpec_merge hwfS hwf6a
      (by fperm hPreSetN :
        (FlintArenaAt arena ar6 ⋆
         FmpzMpolyUnaryCapPre stS xPtr qPtr Q1sc X3.num.nvars alN alQ6 dN dQ6 ⋆ _) mSc)
      fun ok1 ar7 alN7 dN7 m15 _ hwf7a hExt67a hCons67a hNoR1 hCase => ?_
    dsimp only
    -- Group 1: `if (ok != 0) ok = fmpz_mpoly_fit_length(arena, &x->den, 1ULL);`
    fjoin_vars (inv := fun okMid mMid =>
      ∃ (arM : ArenaState) (alNM alDM : Nat) (dNM dDM : BitVec 64 → Prop),
        (okMid = 0#64 ∨ okMid = 1#64) ∧ arM.Wf ∧ ar6.Extends arM ∧
        ar6.Conserves arM (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k) ∧
        (hadRoom = 1#64 → okMid = 1#64 ∧ arM = ar6 ∧ dNM = dN ∧ dDM = dD ∧ alNM = alN ∧
          alDM = alD) ∧
        (okMid = 1#64 →
          ∃ csD esD, csD.length = alDM ∧ 1 ≤ csD.length ∧
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS xPtr Q1sc alNM) dNM ⋆
             WithDom (FmpzMpolyBufAt (xPtr + 40#64) X3.den.nvars X3.den.terms.length csD esD) dDM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid) ∧
        (okMid = 0#64 →
          (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
           WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
           WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
           WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
           WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
           WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid))
    · rintro ⟨arM, alNM, alDM, dNM, dDM, hokM01, hwfM, hExt6M, hCons6M, hHrM, hOkM, hFailM⟩
      -- Group 2: `if (ok != 0) { x->den.coeffs[0]=rd; if (nv>0) exp_zero; x->den.length=1; }`
      refine wp_join0 (fun mDone =>
          (okMid = 1#64 →
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS xPtr Q1sc alNM) dNM ⋆
             WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) (mpolyConst X0.num.nvars rdVal) alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mDone) ∧
          (okMid = 0#64 →
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
             WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mDone))
        (fun _ mDone ⟨hOkD, hFailD⟩ => by
          fsteps_straight
          -- Group 3: `if (ok != 0 && had_room != 0) arena->top = saved_top; return ok;`
          refine wp_join0 (fun mRet => Q (okMid, ()) mRet)
            (fun _ _ h => by fsteps_straight; exact h)
            (fun Jret hJret => ?_)
          fbranch hokNz hokZ
          · have hok1 : okMid = 1#64 := hokM01.elim (fun h => absurd h hokNz) id
            subst hok1
            have hmF := hOkD rfl
            fbranch hhrNz hhrZ
            · have hhrEq1 : hadRoom = 1#64 := hhr01.elim (fun h => absurd h hhrNz) id
              obtain ⟨_, harMEq, hdNMEq, hdDMEq, halNMEq, halDMEq⟩ := hHrM hhrEq1
              subst arM; subst dNM; subst dDM; subst alNM; subst alDM
              have h5 :=
                memDom_merge3_wd
                  (by fperm hmF : (WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
                        WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                          WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mDone)
              obtain ⟨hstTop, hQOk⟩ := hRewOk stS ar6 _ ⟨Q1sc,
                    mpolyConst X3.num.nvars rdVal⟩ mDone hwfS hExt0S
                hwf6a hExt06a hCan5a hEqFin
                hCons06a (by rw [← hX3nv] at h5; fperm h5)
              fsteps_straight; refine wp_st hstTop ?_; fsteps_straight; exact hJret _ hQOk
            · obtain ⟨hwfAb, hExtAb, hConsAb, hA2⟩ := q_canon_absorb_temps (m := mDone)
                (qPtr := qPtr) (pn := pn) (pd := pd) (stF := stS) (Q2sc := Q1sc) (PN := PN)
                (PD := PD) hwfM hExt06a hExt6M hCons06a hCons6M (by fperm hmF)
              exact hJret mDone (hOkNow stS _ ⟨Q1sc, mpolyConst X3.num.nvars rdVal⟩ alNM alDM
                dNM dDM mDone hwfS hExt0S hwfAb hExtAb hCan5a hEqFin hConsAb
                (by rw [← hX3nv] at hA2; fperm hA2))
          · subst hokZ
            have hmF := hFailD rfl
            obtain ⟨hwfAb, hExtAb, hConsAb, hA2⟩ := q_canon_absorb_temps (m := mDone)
              (qPtr := qPtr) (pn := pn) (pd := pd) (stF := stS) (Q2sc := Q1sc) (PN := PN)
              (PD := PD) hwfM hExt06a hExt6M hCons06a hCons6M (by fperm hmF)
            exact hJret mDone (hFailNow stS _ alNM alDM dNM dDM mDone hwfS hExt0S hwfAb hExtAb
              hConsAb (by fperm hA2)))
        (fun Jw hJw => ?_)
      fbranch hokMNz hokMZ
      · have hokM1 : okMid = 1#64 := hokM01.elim (fun h => absurd h hokMNz) id
        subst hokM1
        obtain ⟨csD8, esD8, hcsD8Len, h1le, hm16⟩ := hOkM rfl
        obtain ⟨cD8, eD8, _, hcs8Lt, hnv8Lt, hes8Len, _, hDD8, hflD8⟩ :=
          fmpzMpolyBufAt_withDom_unpack (by fperm hm16 :
            (WithDom (FmpzMpolyBufAt (xPtr +
                  40#64) X3.den.nvars X3.den.terms.length csD8 esD8) dDM ⋆ _) mMid)
        have hldCD8 : loadVal mMid i64 (xPtr + 40#64) = some cD8 :=
          loadVal_cell64 (by fperm hflD8)
        obtain ⟨hstRd, hm16a⟩ := array64_store_idx_mp (i := 0#64) (v := rd)
          (Nat.lt_of_lt_of_le Nat.zero_lt_one h1le)
          (by fperm hflD8 : (array64 cD8 csD8 ⋆ _) mMid)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hm16a
        fsteps_straight; refine wp_ld hldCD8 ?_; fsteps_straight; refine wp_st hstRd ?_
        refine wp_join0 (fun m17 =>
            (cell64 (xPtr + 40#64) cD8 ⋆ cell64 (xPtr + 40#64 + 8#64) eD8 ⋆
             cell64 (xPtr + 40#64 + 16#64) (BitVec.ofNat 64 X3.den.terms.length) ⋆
             cell64 (xPtr + 40#64 + 24#64) (BitVec.ofNat 64 csD8.length) ⋆
             cell64 (xPtr + 40#64 + 32#64) (BitVec.ofNat 64 X3.den.nvars) ⋆
             array64 cD8 (csD8.set 0 rd) ⋆
             array (t := i32) eD8 (List.replicate X3.den.nvars 0#32 ++ esD8.drop X3.den.nvars) ⋆
             FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS xPtr Q1sc alNM) dNM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) m17)
          (fun _ m17 hm17 => by
            fsteps_straight
            obtain ⟨hstL1, hm18⟩ := store_cell64 (m := m17) 1#64
              (by fperm hm17 : (cell64 (xPtr + 40#64 + 16#64) _ ⋆ _) m17)
            have hpackD := fmpzMpolyBufAt_write_const1 (st := stS) (p := xPtr + 40#64)
              (dP := dDM) (m := storeMem m17 i64 (xPtr + 40#64 + 16#64) 1#64)
              (val := rdVal) (Int.ne_of_gt hrdPos)
              (BigInt.Denotes.mono hExt5S hdrd)
              h1le hnv8Lt hcs8Lt hes8Len (by intro k; rw [hDD8 k, hes8Len])
              (by fperm hm18)
            rw [hX3can.1.symm.trans hX3nv, hcsD8Len, hp56] at hpackD
            rw [hp56] at hstL1
            fsteps_straight; dsimp only; refine wp_st_imm hstL1 ?_; fsteps_straight
            exact hJw _ ⟨fun _ => by fperm hpackD, fun h => absurd h (by decide)⟩)
          (fun Jez hJez => ?_)
        fbranch hnvPos hnvZ
        · dsimp only [lift2]
          have hldED8 : loadVal (storeMem mMid i64 (cD8 + 0#64 * 8#64) rd) i64 (xPtr + 48#64) =
            some eD8 := by
            rw [← hp48]; exact loadVal_cell64 (by fperm hm16a)
          have h1e : X3.den.nvars ≤ esD8.length := by
            rw [hes8Len]; calc X3.den.nvars = 1 * X3.den.nvars := (Nat.one_mul _).symm
              _ ≤ csD8.length * X3.den.nvars := Nat.mul_le_mul_right _ h1le
          fsteps_straight; refine wp_ld hldED8 ?_
          refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
          exact q_canon_exp_zero_spec (hnvNat.trans (hX3nv.symm.trans hX3can.1)) h1e
            (by fperm hm16a) fun m17 hm17 => by fsteps_straight; exact hJez m17 (by fperm hm17)
        · have hnv0 : X3.den.nvars = 0 := by
            have h : (BitVec.ofNat 64 X0.num.nvars).toNat ≤ 0 := by simpa using hnvZ
            rw [hnvNat] at h; rw [← hX3can.1, hX3nv]; exact Nat.eq_zero_of_le_zero h
          exact hJez _ (by
            dsimp only [lift2, Arg.val]
            rw [show List.replicate X3.den.nvars 0#32 ++ esD8.drop X3.den.nvars = esD8 from by
              simp only [hnv0, List.replicate_zero, List.drop_zero, List.nil_append]]
            fperm hm16a)
      · subst hokMZ
        exact hJw mMid ⟨fun h => absurd h (by decide), fun _ => hFailM rfl⟩
    · -- Body of Group 1 (`if (ok1 != 0) ok = fmpz_mpoly_fit_length(arena, &x->den, 1ULL)`)
      have hConsN : ar6.Conserves ar7 (fun k => dN k ∨ dD k) (fun k => dN7 k ∨ dD k) :=
        arena_conserves_pair_left hCons67a
      rcases hCase with ⟨rfl, hm15⟩ | ⟨rfl, hm15⟩
      · fguard; fsteps_straight
        have hm15a := fmpzMpolyUnaryCapPost_disj_q (m := m15) hNeXQ (by fperm hm15)
        obtain ⟨csD, esD, hcsDLen, hmBufD⟩ := fmpzMpolyAtCap_withDom_to_bufAt
          (by fperm hm15a :
            (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆ _) m15)
        refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨ar7, X3.den.nvars, X3.den.terms.length, csD, esD, dD, _, hwf7a,
          by fperm hmBufD, ?_⟩
        dsimp only; intro ok2 ar8 csD8 esD8 dD8 m16 hok2 hwf8a hExt78a hCons78a hNoR2
        have hExt68a := ArenaState.Extends.trans hExt67a hExt78a
        have hConsND : ar6.Conserves ar8 (fun k => dN k ∨ dD k) (fun k => dN7 k ∨ dD8 k) :=
          arena_conserves_trans_dom hExt67a hExt78a hwf8a hConsN
            (arena_conserves_pair_right hCons78a)
        refine ⟨fun h1 _ h1le _ _ hm16 => ?_, fun h0 hdEq hm16 => ?_⟩
        · subst h1; fsteps_straight
          exact hJ 1#64 m16 ⟨ar8, alN7, csD8.length, dN7, dD8, Or.inr rfl, hwf8a, hExt68a, hConsND,
            fun hhr => by
              have ⟨hNroom, hDroom⟩ := hhr1 hhr
              have ⟨_, har7Eq, hdN7Eq,
                    halN7Eq⟩ := hNoR1 (Or.inr ⟨by rw [hNvEq, hQ1nv], hNroom⟩)
              subst ar7; subst dN7; subst alN7
              have ⟨_, har8Eq, hdD8Eq, hcsEq, _⟩ := hNoR2 (by rw [hcsDLen]; simpa using hDroom)
              subst ar8; subst dD8; subst csD8
              exact ⟨rfl, rfl, rfl, rfl, rfl, hcsDLen⟩,
            fun _ => ⟨csD8, esD8, rfl, by simpa using h1le, by fperm hm16⟩,
            fun h => absurd h (by decide)⟩
        · subst h0; subst dD8; fsteps_straight
          have hNSl :=
            fmpzMpolyAtCap_to_slotCap_wd
              (by fperm hm16 : (WithDom (FmpzMpolyAtCap stS xPtr Q1sc alN7) dN7 ⋆ _) m16)
          have hDSl := withDom_mono_pred (P' := FmpzMpolySlotCap (xPtr + 40#64) alD)
            (fun _ hb => fmpzMpolyBufAt_to_slotCap hcsDLen hb)
            (by fperm hNSl : (WithDom (FmpzMpolyBufAt (xPtr +
                  40#64) X3.den.nvars X3.den.terms.length csD esD) dD ⋆ _) m16)
          exact hJ 0#64 m16 ⟨ar8, alN7, alD, dN7, dD, Or.inl rfl, hwf8a, hExt68a, hConsND,
            fun hhr => by
              have ⟨hNroom, hDroom⟩ := hhr1 hhr
              have ⟨_, har7Eq, _, _⟩ := hNoR1 (Or.inr ⟨by rw [hNvEq, hQ1nv], hNroom⟩)
              subst ar7
              have ⟨h1, _⟩ := hNoR2 (by rw [hcsDLen]; simpa using hDroom)
              exact absurd h1 (by decide),
            fun h => absurd h (by decide), fun _ => by fperm hDSl⟩
      · fguard; fsteps_straight
        have hm15a := fmpzMpolyUnaryCapFail_disj_q (m := m15) hNeXQ (by fperm hm15)
        have hDSl :=
          fmpzMpolyAtCap_to_slotCap_wd
            (by fperm hm15a : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
                  _) m15)
        exact hJ 0#64 m15 ⟨ar7, alN7, alD, dN7, dD, Or.inl rfl, hwf7a, hExt67a, hConsN,
          fun hhr => by
            have ⟨hNroom, _⟩ := hhr1 hhr
            have ⟨h1, _⟩ := hNoR1 (Or.inr ⟨by rw [hNvEq, hQ1nv], hNroom⟩)
            exact absurd h1 (by decide),
          fun h => absurd h (by decide), fun _ => by fperm hDSl⟩
  · -- Evaluate `had_room = (x->num.alloc >= q->length && x->den.alloc >= 1) ? 1 : 0`
    fsteps_straight; refine wp_ld hldAlN ?_; fsteps_straight; refine wp_ld hldLQ' ?_
    fbranch hgeN hltN
    · fsteps_straight; refine wp_ld hldAlD ?_
      fbranch hgeD hltD
      · exact hJ 1#64 mSc ⟨rfl, Or.inr rfl, fun _ =>
          ⟨by rw [halNNat, hLenEq, hQ1LenNat] at hgeN; rw [hLenEq]; exact hgeN,
           by rw [halDNat] at hgeD; simpa using hgeD⟩⟩
      · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩

set_option maxRecDepth 2048 in
theorem q_canon_branch5a_wp_rel (Rel : FmpzMpolyQ → FmpzMpolyQ → Prop)
    {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 : PoolState} {ar ar6 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q1 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ6 : Nat}
    {dN dD dPn4 dPd5 dQ6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m14 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hdrd : BigInt.Denotes st5 rd rdVal)
    (hPNnv : PN.nvars = X3.num.nvars) (hQ1nv : Q1.nvars = PN.nvars)
    (hCanEq5a : mpolyIsCanonical Q1 →
      mpolyQIsCanonical ⟨mpolyScaleSpec rnVal Q1, mpolyConst X3.num.nvars rdVal⟩ ∧
      Rel ⟨mpolyScaleSpec rnVal Q1, mpolyConst X3.num.nvars rdVal⟩ X0)
    (hwf8 : st8.Wf) (hExt57 : st5.Extends st7) (hExt78 : st7.Extends st8)
    (hExt08 : st.Extends st8) (hwf6a : ar6.Wf) (hExt06a : ar.clearRetired.Extends ar6)
    (hCons06a : ar.clearRetired.Conserves ar6 (fun _ => False) (fun k => dQ6 k ∨ dPd5 k ∨ dPn4 k))
    (hNeQPn : qPtr ≠ pn) (hNeQPd : qPtr ≠ pd) (hNePnPd : pn ≠ pd)
    (hm14 : (MpolyCtxPtrs ctx pool arena st8 ar6 ⋆
      FmpzMpolyBinCapPost st8 qPtr pn pd PN PD Q1 alQ6 alPn4 alPd5 dQ6 dPn4 dPd5 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st7 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st7 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m14)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewFail : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5aExpr xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m14 := by
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt58 := PoolState.Extends.trans hExt57 hExt78
  dsimp only [qcBranch5aExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  have hm14p :=
    fmpzMpolyBinCapPost_disj_q (m := m14) hNeQPn hNeQPd hNePnPd (by fperm hm14)
  have hm14a :=
    mpolyCtxPtrs_unpack (by fperm hm14p : (MpolyCtxPtrs ctx pool arena st8 ar6 ⋆ _) m14)
  have hN14 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
    (by fperm hm14a : (WithDom (FmpzMpolyAtCap st7 xPtr X3.num alN) dN ⋆ _) m14)
  have hD14 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
    (by fperm hN14 : (WithDom (FmpzMpolyAtCap st7 (xPtr + 40#64) X3.den alD) dD ⋆ _) m14)
  have hcanQ1 : mpolyIsCanonical Q1 := by
    rcases sep_iff.mp (by fperm hD14 : (WithDom (FmpzMpolyAtCap st8 qPtr Q1 alQ6) dQ6 ⋆
          _) m14)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cQ1, eQ1, hsQ1, cTailQ1, eTailQ1, hlenEQ1, hu32Q1, hnvQ1Lt, hlenQ1,
      halQ1, hltQ1, hetQ1, _, hdenQ1, hDQ1, hflQ1⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by fperm hD14 : (WithDom (FmpzMpolyAtCap st8 qPtr Q1 alQ6) dQ6 ⋆ _) m14))
  have hQ1LenNat : (BitVec.ofNat 64 Q1.terms.length).toNat = Q1.terms.length := by
    have hlt := Nat.lt_of_le_of_lt (hlenQ1 ▸ halQ1 ▸ Nat.le_add_right _ _) hltQ1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  have hQ1scDir := mpolyScale_direct_nz hcanQ1 (Int.ne_of_gt hrnPos)
  let Q1sc := mpolyScaleSpec rnVal Q1
  have hcanQ1sc := mpolyScale_isCanonical rnVal (fun t ht => (hcanQ1.1 t ht).2)
  obtain ⟨hCan5a, hEqFin⟩ := hCanEq5a hcanQ1
  -- Scale q by rn in-place: while (i < q->length && rn != BI_ONE)
  fwhile_vars (μ := fun i => Q1.terms.length - i.toNat)
    (inv := fun i mSc =>
      ∃ (stS : PoolState) (csS : List (BitVec 64)),
        i.toNat ≤ Q1.terms.length ∧ csS.length = Q1.terms.length ∧
        stS.Wf ∧ st8.Extends stS ∧
        BigIntListDenotes stS (csS.take i.toNat)
          ((Q1.terms.take i.toNat).map fun t => rnVal * t.coeff) ∧
        BigIntListDenotes stS (csS.drop i.toNat)
          ((Q1.terms.drop i.toNat).map (·.coeff)) ∧
        (cell64 qPtr cQ1 ⋆ cell64 (qPtr + 8#64) eQ1 ⋆
         cell64 (qPtr + 16#64) (BitVec.ofNat 64 Q1.terms.length) ⋆
         cell64 (qPtr + 24#64) (BitVec.ofNat 64 alQ6) ⋆
         cell64 (qPtr + 32#64) (BitVec.ofNat 64 Q1.nvars) ⋆
         array64 cQ1 (csS ++ cTailQ1) ⋆
         array (t := i32) eQ1 (mpolyEncodeExps Q1.terms ++ eTailQ1) ⋆
         FlintArenaAt arena ar6 ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
         WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
         WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
         WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mSc)
  · rintro ⟨stS, csS, hiLe, hcsLen, hwfS, hExt8S, hdPre, hdPost, hmSc⟩
    have hExt5S := PoolState.Extends.trans hExt58 hExt8S
    have hExt0S := PoolState.Extends.trans hExt08 hExt8S
    have hldLQ : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q1.terms.length) :=
      loadVal_cell64 (by fperm hmSc)
    refine wp_join0 (fun mSc' => mSc' = mSc ∧
        (i.toNat = Q1.terms.length ∨ rnVal = 1))
      (fun _ mSc' ⟨hmEq, hDone⟩ => ?_) (fun Jsc hJsc => ?_)
    · rcases hmEq.symm with rfl; fsteps_straight
      have hdenFull : BigIntListDenotes stS csS (Q1sc.terms.map (·.coeff)) := by
        dsimp only [Q1sc]; rw [hQ1scDir, List.map_map]
        rcases hDone with hiEq | hrn1
        · rw [hiEq, List.take_of_length_le (Nat.le_of_eq hcsLen), List.take_length] at hdPre
          exact hdPre
        · rw [← List.take_append_drop i.toNat csS, ← List.take_append_drop i.toNat Q1.terms,
            List.map_append]
          refine BigIntListDenotes.append hdPre ?_
          simpa [hrn1, Function.comp_def] using hdPost
      have hEncEq : mpolyEncodeExps Q1sc.terms = mpolyEncodeExps Q1.terms := by
        dsimp only [Q1sc]; rw [hQ1scDir]; unfold mpolyEncodeExps; simp [List.flatMap_map]
      have hLenEq : Q1sc.terms.length = Q1.terms.length := by
        dsimp only [Q1sc]; rw [hQ1scDir]; simp
      have hNvEq : Q1sc.nvars = Q1.nvars := by dsimp only [Q1sc]; rw [hQ1scDir]
      have hu32Sc : mpolyExpsU32 Q1sc.terms := by
        dsimp only [Q1sc]; rw [hQ1scDir]; intro u hu; simp only [List.mem_map] at hu
        rcases hu with ⟨t, ht, rfl⟩; exact hu32Q1 t ht
      have hQscPack := fmpzMpolyAtCap_withDom_pack (m := mSc) (D := dQ6)
        (p := qPtr) (cPtr := cQ1) (ePtr := eQ1) (P := Q1sc) (alloc := alQ6)
        (hs := csS) (cTail := cTailQ1) (eTail := eTailQ1)
        hcanQ1sc hu32Sc (by rw [hNvEq]; exact hnvQ1Lt) (by rw [hLenEq]; exact hcsLen)
        (by rw [hcsLen, ← hlenQ1]; exact halQ1) hltQ1 (by rw [hNvEq]; exact hetQ1)
        hdenFull (by intro k; rw [hDQ1 k, hNvEq])
        (by rw [hLenEq, hNvEq, hEncEq]; fperm hmSc)
      -- Compute had_room and write Q1sc -> x->num, mpolyConst nv rdVal -> x->den!
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltN_, _, _, _, _, hflNs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by fperm hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc))
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltD_, _, _, _, _, hflDs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by fperm hQscPack : (WithDom (FmpzMpolyAtCap stS (xPtr +
            40#64) X3.den alD) dD ⋆ _) mSc))
      have halNNat : (BitVec.ofNat 64 alN).toNat = alN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hltN_ (by decide))]
      have halDNat : (BitVec.ofNat 64 alD).toNat = alD := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hltD_ (by decide))]
      have hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN) :=
        loadVal_cell64 (by fperm hflNs)
      have hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD) := by
        rw [← hp64]; exact loadVal_cell64 (by fperm hflDs)
      have hldLQ' : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q1sc.terms.length) := by
        rw [hLenEq]; exact hldLQ
      exact q_canon_branch5a_write_wp Rel hSet hFit hExpZero (pn := pn) (pd := pd) (PN := PN)
        (PD := PD) (alPn4 := alPn4) (alPd5 := alPd5) (alQ6 := alQ6) hwfSt hwfAr hX0nv hX0Dne hnvLt
        hX3nv hX3can hX3ne hrnPos hrdPos hdrd (hQ1nv.trans hPNnv) hQ1LenNat hLenEq hNvEq hCan5a
        hEqFin hwfS hExt08 hExt8S hwf6a hExt06a hCons06a halNNat halDNat hldAlN
        hldAlD hldLQ' (by fperm hQscPack) hExt58 hFailNow hOkNow hRewOk
    · fsteps_straight
      fsteps_straight; refine wp_ld hldLQ ?_
      fbranch hiLt hiGe
      · rw [hQ1LenNat] at hiLt
        fbranch hrnNe1 hrnEq1
        · have hldCQ : loadVal mSc i64 qPtr = some cQ1 := loadVal_cell64 (by fperm hmSc)
          have hiLtCs : i.toNat < csS.length := hcsLen.symm ▸ hiLt
          have hiLtApp : i.toNat < (csS ++ cTailQ1).length := by
            rw [List.length_append]; exact Nat.lt_of_lt_of_le hiLtCs (Nat.le_add_right _ _)
          have halEqQ1 : Q1.terms.length + cTailQ1.length = alQ6 := hlenQ1 ▸ halQ1
          have hldCi : loadVal mSc i64 (cQ1 + i * 8#64) = some (csS[i.toNat]'hiLtCs) := by
            have h := array64_load_idx_mp (m := mSc) (a := cQ1) (xs := csS ++ cTailQ1) (i := i)
              hiLtApp (by fperm hmSc)
            rw [List.getElem_append_left hiLtCs] at h; exact h
          have hdCi : BigInt.Denotes stS (csS[i.toNat]'hiLtCs) (Q1.terms[i.toNat]'hiLt).coeff :=
            by
            have h := BigIntListDenotes.getElem hdPost 0
              (by rw [List.length_drop]; exact Nat.sub_pos_of_lt hiLtCs)
              (by rw [List.length_map, List.length_drop]; exact Nat.sub_pos_of_lt hiLt)
            simpa [List.getElem_drop, List.getElem_map] using h
          fsteps_straight; refine wp_ld hldCQ ?_; fsteps_straight; refine wp_ld hldCi ?_
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stS, (Q1.terms[i.toNat]'hiLt).coeff, rnVal, _, hwfS, hdCi,
            BigInt.Denotes.mono hExt5S hdrn,
            by fperm hmSc, ?_⟩
          dsimp only; intro sc stS1 mSc1 hwfS1 hExtSS1 hscRes hmSc1
          have hExt0S1 := PoolState.Extends.trans hExt0S hExtSS1
          fbranch hsc0 hscNz
          · have h0 :=
              fmpzMpolyBufAt_withDom_pack (m := mSc1) (p := qPtr) (cPtr := cQ1) (ePtr := eQ1)
              (nv := Q1.nvars) (n := Q1.terms.length) (cs := csS ++ cTailQ1)
              (es := mpolyEncodeExps Q1.terms ++ eTailQ1) (D := dQ6)
              (by rw [List.length_append, hcsLen]; exact Nat.le_add_right _ _)
              (by rw [List.length_append, hcsLen, halEqQ1]; exact hltQ1) hnvQ1Lt
              (by rw [List.length_append, mpolyEncodeExps_length hlenEQ1, hetQ1,
                List.length_append, hcsLen, ← Nat.add_mul])
              (by intro k; rw [hDQ1 k, List.length_append, hcsLen,
                List.length_append, mpolyEncodeExps_length hlenEQ1, hetQ1, ← Nat.add_mul,
                halEqQ1])
              (by rw [List.length_append, hcsLen, halEqQ1]; fperm hmSc1)
            have h5 :=
              memDom_merge3_wd (by fperm h0 : (WithDom _ dQ6 ⋆
                    WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                      WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mSc1)
            have h6 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by fperm h5 : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc1)
            have h7 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by fperm h6 : (WithDom (FmpzMpolyAtCap stS (xPtr +
                  40#64) X3.den alD) dD ⋆ _) mSc1)
            exact hRewFail stS1 ar6 _ alN alD mSc1 hwfS1 hExt0S1 hwf6a hExt06a hCons06a
              (by fperm h7)
          · have hdsc : BigInt.Denotes stS1 sc (rnVal * (Q1.terms[i.toNat]'hiLt).coeff) := by
              rw [Int.mul_comm]; exact hscRes.elim (fun h => absurd h hscNz) id
            have hldCQ1 : loadVal mSc1 i64 qPtr = some cQ1 :=
              loadVal_cell64 (by fperm hmSc1)
            obtain ⟨hstSc, hmSc2⟩ := array64_store_idx_mp (i := i) (v := sc)
              hiLtApp (by fperm hmSc1 : (array64 cQ1 (csS ++ cTailQ1) ⋆ _) mSc1)
            rw [List.set_append_left (h := hiLtCs)] at hmSc2
            have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
              qc_bv_add1_lt hiLt (Nat.lt_of_le_of_lt (hlenQ1 ▸ halQ1 ▸ Nat.le_add_right _ _) hltQ1)
            fsep_apply! [mpolyAtCap_wd_mono hExtSS1] at hmSc2
            fsteps_straight; refine wp_ld hldCQ1 ?_; fsteps_straight; dsimp only
            refine wp_st hstSc ?_; fsteps_straight
            have hStepD := qc_scale_step_denotes hExtSS1 hcsLen hiLt hdPre hdPost hdsc
            exact hBack (i + 1#64) _
              (by rw [hi1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _))
              ⟨stS1, csS.set i.toNat sc, by rw [hi1]; exact hiLt,
              by simp [hcsLen], hwfS1, PoolState.Extends.trans hExt8S hExtSS1,
              by rw [hi1]; exact hStepD.1, by rw [hi1]; exact hStepD.2, by fperm hmSc2⟩
        · have hrn1 : rnVal = 1 :=
            (BigInt.Denotes.eq_three_iff (BigInt.Denotes.mono
              hExt5S hdrn)).mp hrnEq1
          exact hJsc mSc ⟨rfl, Or.inr hrn1⟩
      · rw [hQ1LenNat] at hiGe; exact hJsc mSc ⟨rfl, Or.inl (Nat.le_antisymm hiLe hiGe)⟩
  · fsteps_straight
    exact hJ 0#64 m14 ⟨st8, hsQ1, Nat.zero_le _, hlenQ1, hwf8,
      PoolState.Extends.refl st8, by simp [BigIntListDenotes],
      by simpa using hdenQ1, by fperm hflQ1⟩

theorem q_canon_branch5a_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 : PoolState} {ar ar6 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q1 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ6 : Nat}
    {dN dD dPn4 dPd5 dQ6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m14 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hdrd : BigInt.Denotes st5 rd rdVal)
    (hcanPN : mpolyIsCanonical PN) (hcanPD : mpolyIsCanonical PD)
    (hPNnv : PN.nvars = X3.num.nvars) (hPDnv : PD.nvars = X3.den.nvars)
    (hScN : mpolyScaleSpec rnVal PN = X3.num) (hScD : mpolyScaleSpec rdVal PD = X3.den)
    (hQ1nv : Q1.nvars = PN.nvars) (hMul1 : mpolyMul Q1 PD = PN)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den) (hX3eq : mpolyQEquiv X3 X0)
    (hwf8 : st8.Wf) (hExt57 : st5.Extends st7) (hExt78 : st7.Extends st8)
    (hExt08 : st.Extends st8) (hwf6a : ar6.Wf) (hExt06a : ar.clearRetired.Extends ar6)
    (hCons06a : ar.clearRetired.Conserves ar6 (fun _ => False) (fun k => dQ6 k ∨ dPd5 k ∨ dPn4 k))
    (hNeQPn : qPtr ≠ pn) (hNeQPd : qPtr ≠ pd) (hNePnPd : pn ≠ pd)
    (hm14 : (MpolyCtxPtrs ctx pool arena st8 ar6 ⋆
      FmpzMpolyBinCapPost st8 qPtr pn pd PN PD Q1 alQ6 alPn4 alPd5 dQ6 dPn4 dPd5 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st7 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st7 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m14)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → mpolyQEquiv XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewFail : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → mpolyQEquiv XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5aExpr xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m14 :=
  q_canon_branch5a_wp_rel mpolyQEquiv hMulOom hSet hFit hExpZero hwfSt hwfAr hX0nv hX0Dne hnvLt
    hX3nv hX3can hX3ne hrnPos hrdPos hdrn hdrd hPNnv hQ1nv
    (fun hcanQ1 =>
      let ⟨hCan5a, hEq5a⟩ := mpolyQEquiv_divexact_pn_pd hX3can hX3ne hrnPos hrdPos
        hcanPN hcanPD hcanQ1 hPNnv (hPDnv.trans hX3can.1.symm) (hQ1nv.trans hPNnv) hScN hScD hMul1
      ⟨hCan5a, mpolyQCanon_equiv_step hX3can hCan5a hX0NL hX0DL hX0nv hEq5a hX3eq⟩)
    hwf8 hExt57 hExt78 hExt08 hwf6a hExt06a hCons06a hNeQPn hNeQPd hNePnPd hm14
    hFailNow hOkNow hRewFail hRewOk

private theorem q_canon_b5b_mono_temps {stS stN : PoolState} {qPtr pn pd : BitVec 64}
    {Q2sc PN PD : FmpzMpoly} {alQ7 alPn4 alPd5 : Nat}
    {dQ7 dPn4 dPd5 : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m : Mem 64}
    (hExt : stS.Extends stN)
    (hm : (WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
      WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
      WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R') m) :
    (WithDom (FmpzMpolyAtCap stN qPtr Q2sc alQ7) dQ7 ⋆
     WithDom (FmpzMpolyAtCap stN pn PN alPn4) dPn4 ⋆
     WithDom (FmpzMpolyAtCap stN pd PD alPd5) dPd5 ⋆ R') m := by
  have h1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
    (by fperm hm : (WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆ _) m)
  have h2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
    (by fperm h1 : (WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) m)
  have h3 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
    (by fperm h2 : (WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ _) m)
  fperm h3

set_option maxRecDepth 2048 in
private theorem q_canon_branch5b_write_wp (Rel : FmpzMpolyQ → FmpzMpolyQ → Prop)
    {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    {ctx pool arena xPtr pn pd qPtr rn : Val i64}
    {st st5 st9 stS : PoolState} {ar ar7 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q2 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ7 : Nat}
    {dN dD dPn4 dPd5 dQ7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mSc : Mem 64}
    (_hwfSt : st.Wf) (_hwfAr : ar.Wf) (_hX0nv : X0.num.nvars = X0.den.nvars)
    (_hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (_hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (_hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hQ2nv : Q2.nvars = PD.nvars) (hPDnv :
      PD.nvars = X3.den.nvars)
    (hQ2LenNat : (BitVec.ofNat 64 Q2.terms.length).toNat = Q2.terms.length)
    (hLenEq : (mpolyScaleSpec rdVal Q2).terms.length = Q2.terms.length)
    (hNvEq : (mpolyScaleSpec rdVal Q2).nvars = Q2.nvars)
    (hcanQ2sc : mpolyIsCanonical (mpolyScaleSpec rdVal Q2))
    (hQ2scNe : (mpolyScaleSpec rdVal Q2).terms ≠ [])
    (hNum2Ne : (mpolyConst X3.num.nvars rnVal).terms ≠ [])
    (hPosRel : mpolyQIsCanonical ⟨mpolyConst X3.num.nvars rnVal, mpolyScaleSpec rdVal Q2⟩ →
      Rel ⟨mpolyConst X3.num.nvars rnVal, mpolyScaleSpec rdVal Q2⟩ X0)
    (hNegRel : (match (mpolyScaleSpec rdVal Q2).terms with | t :: _ => t.coeff < 0 | [] => False) →
      let XF : FmpzMpolyQ := ⟨mpolyNeg (mpolyConst X3.num.nvars rnVal),
        mpolyNeg (mpolyScaleSpec rdVal Q2)⟩
      mpolyQIsCanonical XF ∧ Rel XF X0)
    (hwfS : stS.Wf) (hExt09 : st.Extends st9) (hExt9S : st9.Extends stS)
    (hwf7a : ar7.Wf) (hExt07a : ar.clearRetired.Extends ar7)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False) (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k))
    (halNNat : (BitVec.ofNat 64 alN).toNat = alN)
    (halDNat : (BitVec.ofNat 64 alD).toNat = alD)
    (hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN))
    (hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD))
    (hldLQ' : loadVal mSc i64 (qPtr + 16#64) =
      some (BitVec.ofNat 64 (mpolyScaleSpec rdVal Q2).terms.length))
    (hQscPack : (WithDom (FmpzMpolyAtCap stS qPtr (mpolyScaleSpec rdVal Q2) alQ7) dQ7 ⋆
      (FlintArenaAt arena ar7 ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
       WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
       WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
       WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R)) mSc)
    (hExt59 : st5.Extends st9)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5bWriteExpr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn
      (BitVec.ofNat 64 ar.top) qPtr) mSc := by
  let Q2sc := mpolyScaleSpec rdVal Q2
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt0S := PoolState.Extends.trans hExt09 hExt9S
  have hExt5S := PoolState.Extends.trans hExt59 hExt9S
  dsimp only [qcBranch5bWriteExpr, qcBranch5bExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp1Body, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fjoin_vars (inv := fun hadRoom mR =>
    mR = mSc ∧ (hadRoom = 0#64 ∨ hadRoom = 1#64) ∧
    (hadRoom = 1#64 → 1 ≤ alN ∧ Q2sc.terms.length ≤ alD))
  · rintro ⟨hmREq, hhr01, hhr1⟩; rcases hmREq.symm with rfl
    -- Fit num to 1, write rn, set den = q, negate both if den lead < 0!
    obtain ⟨csN, esN, hcsNLen, hmBufN⟩ := fmpzMpolyAtCap_withDom_to_bufAt
      (by fperm hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc)
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine fmpzMpolyFitLengthSpec_merge hwf7a
      (by fperm hmBufN :
        (FlintArenaAt arena ar7 ⋆
         WithDom (FmpzMpolyBufAt xPtr X3.num.nvars X3.num.terms.length csN esN) dN ⋆ _) mSc)
      fun ok1 ar8 csN8 esN8 dN8 m16 _ hwf8a hExt78a hCons78a hNoR1 hCase => ?_
    dsimp only
    fjoin_vars (inv := fun okMid mMid =>
      ∃ (arM : ArenaState) (alNM alDM : Nat) (dNM dDM : BitVec 64 → Prop),
        (okMid = 0#64 ∨ okMid = 1#64) ∧ arM.Wf ∧ ar7.Extends arM ∧
        ar7.Conserves arM (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k) ∧
        (hadRoom = 1#64 → okMid = 1#64 ∧ arM = ar7 ∧ dNM = dN ∧ dDM = dD ∧ alNM = alN ∧
          alDM = alD) ∧
        (okMid = 1#64 →
          (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
           WithDom (FmpzMpolyAtCap stS xPtr (mpolyConst X3.num.nvars rnVal) alNM) dNM ⋆
           WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) Q2sc alDM) dDM ⋆
           WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
           WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
           WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid) ∧
        (okMid = 0#64 →
          (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
           WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
           WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
           WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
           WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
           WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid))
    · rintro ⟨arM, alNM, alDM, dNM, dDM, hokM01, hwfM, hExt7M, hCons7M, hHrM, hOkM, hFailM⟩
      -- `if (ok != 0 && bi_is_neg(pool, x->den.coeffs[0]) != 0) neg both`
      fjoin_vars (inv := fun okFinal mFin =>
        ∃ (stF : PoolState) (XF : FmpzMpolyQ),
          (okFinal = 0#64 ∨ okFinal = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
          (okFinal = 1#64 → mpolyQIsCanonical XF ∧ Rel XF X0 ∧
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
             WithDom (FmpzMpolyAtCap stF xPtr XF.num alNM) dNM ⋆
             WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
             WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mFin) ∧
          (okFinal = 0#64 →
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
             WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
             WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
             WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mFin))
      · rintro ⟨stF, XF, hokF01, hwfF, hExt0F, hOkF, hFailF⟩
        refine wp_join0 (fun mRet => Q (okFinal, ()) mRet)
          (fun _ _ h => by fsteps_straight; exact h)
          (fun Jret hJret => ?_)
        fbranch hokNz hokZ
        · have hok1 : okFinal = 1#64 := hokF01.elim (fun h => absurd h hokNz) id
          subst hok1
          obtain ⟨hCanF, hEqF, hmF⟩ := hOkF rfl
          fbranch hhrNz hhrZ
          · have hhrEq1 : hadRoom = 1#64 := hhr01.elim (fun h => absurd h hhrNz) id
            obtain ⟨_, harMEq, hdNMEq, hdDMEq, halNMEq, halDMEq⟩ := hHrM hhrEq1
            subst arM; subst dNM; subst dDM; subst alNM; subst alDM
            have h5 :=
              memDom_merge3_wd
                (by fperm hmF : (WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
                      WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆
                        WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆ _) mFin)
            obtain ⟨hstTop,
                  hQOk⟩ :=
                    hRewOk stF ar7 _ XF mFin hwfF hExt0F hwf7a hExt07a hCanF hEqF hCons07a
                      (by fperm h5)
            fsteps_straight; refine wp_st hstTop ?_; fsteps_straight; exact hJret _ hQOk
          · obtain ⟨hwfAb, hExtAb, hConsAb, hA2⟩ := q_canon_absorb_temps (m := mFin)
              (qPtr := qPtr) (pn := pn) (pd := pd) (stF := stF) (Q2sc := Q2sc) (PN := PN)
              (PD := PD) (alQ7 := alQ7) (alPn4 := alPn4) (alPd5 := alPd5) hwfM hExt07a hExt7M
              hCons07a hCons7M (by fperm hmF)
            exact hJret mFin (hOkNow stF _ XF alNM alDM dNM dDM mFin hwfF hExt0F hwfAb hExtAb
              hCanF hEqF hConsAb (by fperm hA2))
        · subst hokZ
          have hmF := hFailF rfl
          obtain ⟨hwfAb, hExtAb, hConsAb, hA2⟩ := q_canon_absorb_temps (m := mFin)
            (qPtr := qPtr) (pn := pn) (pd := pd) (stF := stF) (Q2sc := Q2sc) (PN := PN)
            (PD := PD) (alQ7 := alQ7) (alPn4 := alPn4) (alPd5 := alPd5) hwfM hExt07a hExt7M
            hCons07a hCons7M (by fperm hmF)
          exact hJret mFin (hFailNow stF _ alNM alDM dNM dDM mFin hwfF hExt0F hwfAb hExtAb
            hConsAb (by fperm hA2))
      · -- Evaluate `if (ok != 0 && bi_is_neg(pool, x->den.coeffs[0]) != 0)`
        have hJOut := hJ
        fbranch hokMNz hokMZ
        · have hokM1 : okMid = 1#64 := hokM01.elim (fun h => absurd h hokMNz) id
          subst hokM1
          have hmM := hOkM rfl
          rcases hQ2H : Q2sc.terms with _ | ⟨q20, q2Rest⟩
          · exact absurd hQ2H hQ2scNe
          obtain ⟨cQ2m, _, hsQ2m, cTailQ2m, _, _, _, _, hlenQ2m, _, _, _, _, hdenQ2m, _, hflQ2m⟩ :=
            fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
              (by fperm hmM : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) Q2sc alDM) dDM ⋆
                    _) mMid))
          have hldCDm : loadVal mMid i64 (xPtr + 40#64) = some cQ2m :=
            loadVal_cell64 (by fperm hflQ2m)
          have hldC0m : loadVal mMid i64 (cQ2m + 0#64 * 8#64) =
            some (hsQ2m[0]'(by rw [hlenQ2m, hQ2H]; simp)) := by
            have h :=
              array64_load_idx_mp (m := mMid) (a := cQ2m) (xs := hsQ2m ++ cTailQ2m) (i := 0#64)
              (by rw [List.length_append, hlenQ2m, hQ2H]
                  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _))
              (by fperm hflQ2m)
            simp only [BitVec.toNat_ofNat, Nat.zero_mod,
              List.getElem_append_left
                (by rw [hlenQ2m, hQ2H]; simp : 0 < hsQ2m.length)] at h; exact h
          have hdC0m : BigInt.Denotes stS (hsQ2m[0]'(by rw [hlenQ2m, hQ2H]; simp)) q20.coeff := by
            have h :=
              BigIntListDenotes.getElem hdenQ2m 0 (by rw [hlenQ2m, hQ2H]; simp) (by simp [hQ2H])
            simpa [hQ2H, List.getElem_map] using h
          fsteps_straight; refine wp_ld hldCDm ?_; fsteps_straight; refine wp_ld hldC0m ?_
          refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨stS, q20.coeff, _, hwfS, hdC0m, by fperm hmM, ?_⟩
          have hQ2scNv : (mpolyConst X3.num.nvars rnVal).nvars = Q2sc.nvars := by
            rw [mpolyConst_nvars, hNvEq, hQ2nv, hPDnv]; exact hX3can.1
          by_cases hnegQ : q20.coeff < 0
          · simp only [hnegQ, ↓reduceIte]
            fguard; fsteps_straight
            -- Inner group for `if (neg(num)==0 || neg(den)==0) { ok = 0; }`
            fjoin_vars (inv := fun okNeg mNeg =>
              ∃ (stF : PoolState) (XF : FmpzMpolyQ),
                (okNeg = 0#64 ∨ okNeg = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
                (okNeg = 1#64 → mpolyQIsCanonical XF ∧ Rel XF X0 ∧
                  (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                   WithDom (FmpzMpolyAtCap stF xPtr XF.num alNM) dNM ⋆
                   WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDM) dDM ⋆
                   WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
                   WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
                   WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mNeg) ∧
                (okNeg = 0#64 →
                  (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                   WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
                   WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
                   WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
                   WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
                   WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mNeg))
            · intro hNegInv; fsteps_straight; exact hJOut okNeg mNeg hNegInv
            · have hCtxM := mpolyCtxPtrs_pack (m := mMid) (by fperm hmM)
              have hPreN := fmpzMpolyUnaryCapPre_self_q (by fperm hCtxM :
                (WithDom (FmpzMpolyAtCap stS xPtr (mpolyConst X3.num.nvars rnVal) alNM) dNM ⋆
                  _) mMid)
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stS, arM, mpolyConst X3.num.nvars rnVal,
                (mpolyConst X3.num.nvars rnVal).nvars, alNM, alNM, dNM, dNM, _,
                hwfS, hwfM, by fperm hPreN, ?_⟩
              dsimp only; intro rcN1 stN1 arN1 alN1 dN1 mN1 _ hwfN1 hExtSN1 _ _ _ hNoRN1
              have ⟨harN1, hdN1, halN1⟩ := hNoRN1 (Or.inl rfl)
              subst arN1; subst dN1; subst alN1
              have hExt0N1 := PoolState.Extends.trans hExt0S hExtSN1
              refine ⟨fun h1 hmN1 => ?_, fun h0 hmN1 => ?_⟩
              · subst h1; fguard; fsteps_straight
                have hmN1a := fmpzMpolyUnaryCapPost_self_q (m := mN1) (by fperm hmN1)
                have hDN1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSN1 ha)
                  (by fperm hmN1a : (WithDom (FmpzMpolyAtCap stS (xPtr +
                    40#64) Q2sc alDM) dDM ⋆ _) mN1)
                have hPreD := fmpzMpolyUnaryCapPre_self_q (by fperm hDN1 :
                  (WithDom (FmpzMpolyAtCap stN1 (xPtr + 40#64) Q2sc alDM) dDM ⋆ _) mN1)
                refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨pool, arena, stN1, arM, Q2sc, Q2sc.nvars, alDM, alDM, dDM, dDM, _,
                  hwfN1, hwfM, by fperm hPreD, ?_⟩
                dsimp only; intro rcN2 stN2 arN2 alD2 dD2 mN2 _ hwfN2 hExtN12 _ _ _ hNoRN2
                have ⟨harN2, hdD2, halD2⟩ := hNoRN2 (Or.inl rfl)
                subst arN2; subst dD2; subst alD2
                have hExt0N2 := PoolState.Extends.trans hExt0N1 hExtN12
                have hExtSN2 := PoolState.Extends.trans hExtSN1 hExtN12
                refine ⟨fun h1 hmN2 => ?_, fun h0 hmN2 => ?_⟩
                · subst h1; fguard; fsteps_straight
                  have hmN2p := fmpzMpolyUnaryCapPost_self_q (m := mN2) (by fperm hmN2)
                  have hmN2a :=
                    mpolyCtxPtrs_unpack
                      (by fperm hmN2p : (MpolyCtxPtrs ctx pool arena stN2 arM ⋆ _) mN2)
                  have hN' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtN12 ha)
                    (by fperm hmN2a : (WithDom (FmpzMpolyAtCap stN1 xPtr _ alNM) dNM ⋆
                          _) mN2)
                  have hPd' := q_canon_b5b_mono_temps (qPtr := qPtr) (pn := pn) (pd := pd)
                    (Q2sc := Q2sc) (PN := PN) (PD := PD) (m := mN2) hExtSN2 (by fperm hN')
                  have ⟨hCanNeg, hEqFin⟩ := hNegRel (by rw [hQ2H]; exact hnegQ)
                  exact hJ 1#64 mN2 ⟨stN2,
                        ⟨mpolyNeg (mpolyConst X3.num.nvars rnVal), mpolyNeg Q2sc⟩,
                    Or.inr rfl, hwfN2, hExt0N2, fun _ => ⟨hCanNeg, hEqFin, by fperm hPd'⟩,
                    fun h => absurd h (by decide)⟩
                · subst h0; fguard; fsteps_straight
                  have hmN2p := fmpzMpolyUnaryCapFail_self_q (m := mN2) (by fperm hmN2)
                  have hmN2a :=
                    mpolyCtxPtrs_unpack
                      (by fperm hmN2p : (MpolyCtxPtrs ctx pool arena stN2 arM ⋆ _) mN2)
                  have hN' :=
                    fmpzMpolyAtCap_to_slotCap_wd
                      (by fperm hmN2a : (WithDom (FmpzMpolyAtCap stN1 xPtr _ alNM) dNM ⋆
                            _) mN2)
                  have hPd' := q_canon_b5b_mono_temps (qPtr := qPtr) (pn := pn) (pd := pd)
                    (Q2sc := Q2sc) (PN := PN) (PD := PD) (m := mN2) hExtSN2 (by fperm hN')
                  exact hJ 0#64 mN2 ⟨stN2, X3, Or.inl rfl, hwfN2, hExt0N2,
                    fun h => absurd h (by decide), fun _ => by fperm hPd'⟩
              · subst h0; fguard; fsteps_straight
                have hmN1p := fmpzMpolyUnaryCapFail_self_q (m := mN1) (by fperm hmN1)
                have hmN1a :=
                  mpolyCtxPtrs_unpack
                    (by fperm hmN1p : (MpolyCtxPtrs ctx pool arena stN1 arM ⋆ _) mN1)
                have hD' :=
                  fmpzMpolyAtCap_to_slotCap_wd
                    (by fperm hmN1a : (WithDom (FmpzMpolyAtCap stS (xPtr +
                      40#64) Q2sc alDM) dDM ⋆ _) mN1)
                have hPd' := q_canon_b5b_mono_temps (qPtr := qPtr) (pn := pn) (pd := pd)
                  (Q2sc := Q2sc) (PN := PN) (PD := PD) (m := mN1) hExtSN1 (by fperm hD')
                exact hJ 0#64 mN1 ⟨stN1, X3, Or.inl rfl, hwfN1, hExt0N1,
                  fun h => absurd h (by decide), fun _ => by fperm hPd'⟩
          · simp only [hnegQ, ↓reduceIte]
            fguard; fsteps_straight
            have hposQ : 0 < q20.coeff := by
              have hnz :=
                (hcanQ2sc.1 q20
                  (by change q20 ∈ Q2sc.terms; rw [hQ2H]; exact List.mem_cons_self ..)).1
              exact (Int.le_iff_lt_or_eq.mp (Int.not_lt.mp hnegQ)).resolve_right (Ne.symm hnz)
            have hCanPos := mpolyQIsCanonical_of_pos_lead hQ2scNv
              (mpolyConst_isCanonical _ rnVal) hcanQ2sc hNum2Ne hQ2scNe
              (by rw [hQ2H]; exact hposQ)
            exact hJOut 1#64 mMid ⟨stS, ⟨mpolyConst X3.num.nvars rnVal, Q2sc⟩, Or.inr rfl, hwfS,
                  hExt0S,
              fun _ => ⟨hCanPos, hPosRel hCanPos, hmM⟩,
              fun h => absurd h (by decide)⟩
        · subst hokMZ
          exact hJOut 0#64 mMid ⟨stS, X3, Or.inl rfl, hwfS, hExt0S,
            fun h => absurd h (by decide), fun _ => hFailM rfl⟩
    · -- Body after `fmpz_mpoly_fit_length(arena, &x->num, 1)`
      have hConsN : ar7.Conserves ar8 (fun k => dN k ∨ dD k) (fun k => dN8 k ∨ dD k) :=
        arena_conserves_pair_left hCons78a
      rcases hCase with ⟨rfl, _, h1le, _, _, hm16⟩ | ⟨rfl, hdEq, hm16⟩
      · fguard; fsteps_straight
        obtain ⟨cN8, eN8, _, hcs8Lt, hnv8Lt, hes8Len, _, hDN8, hflN8⟩ :=
          fmpzMpolyBufAt_withDom_unpack (by fperm hm16 :
            (WithDom (FmpzMpolyBufAt xPtr X3.num.nvars X3.num.terms.length csN8 esN8) dN8 ⋆ _) m16)
        have hldCN8 : loadVal m16 i64 xPtr = some cN8 := loadVal_cell64 (by fperm hflN8)
        have h1CsN : 1 ≤ csN8.length := by simpa using h1le
        obtain ⟨hstRn, hm16a⟩ := array64_store_idx_mp (i := 0#64) (v := rn)
          (Nat.lt_of_lt_of_le Nat.zero_lt_one h1CsN)
          (by fperm hflN8 : (array64 cN8 csN8 ⋆ _) m16)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hm16a
        fsteps_straight; refine wp_ld hldCN8 ?_; fsteps_straight; dsimp only
        refine wp_st hstRn ?_
        refine wp_join0 (fun m17 =>
            (cell64 xPtr cN8 ⋆ cell64 (xPtr + 8#64) eN8 ⋆
             cell64 (xPtr + 16#64) (BitVec.ofNat 64 X3.num.terms.length) ⋆
             cell64 (xPtr + 24#64) (BitVec.ofNat 64 csN8.length) ⋆
             cell64 (xPtr + 32#64) (BitVec.ofNat 64 X3.num.nvars) ⋆
             array64 cN8 (csN8.set 0 rn) ⋆
             array (t := i32) eN8 (List.replicate X3.num.nvars 0#32 ++ esN8.drop X3.num.nvars) ⋆
             FlintArenaAt arena ar8 ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) m17)
          (fun _ m17 hm17 => by
            fsteps_straight
            obtain ⟨hstL1, hm18⟩ := store_cell64 (m := m17) 1#64
              (by fperm hm17 : (cell64 (xPtr + 16#64) _ ⋆ _) m17)
            have hpackN := fmpzMpolyBufAt_write_const1 (st := stS) (p := xPtr) (dP := dN8)
              (m := storeMem m17 i64 (xPtr + 16#64) 1#64)
              (val := rnVal) (Int.ne_of_gt hrnPos)
              (BigInt.Denotes.mono hExt5S hdrn)
              (by simpa using h1le) hnv8Lt hcs8Lt hes8Len
              (by intro k; rw [hDN8 k, hes8Len]) (by fperm hm18)
            have hNeDQ : xPtr + 40#64 ≠ qPtr :=
              fmpzMpolyAtCap_withDom_disj_ne (m :=
                    storeMem m17 i64 (xPtr + 16#64) 1#64) (by fperm hpackN)
            have hDSl := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
              (by fperm hpackN : (WithDom (FmpzMpolyAtCap stS (xPtr +
                40#64) X3.den alD) dD ⋆ _) (storeMem m17 i64 (xPtr + 16#64) 1#64))
            have hPreSetD := fmpzMpolyUnaryCapPre_disj_q hNeDQ (by fperm hDSl :
              (WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) X3.den.nvars alD) dD ⋆
               WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
                 _) (storeMem m17 i64 (xPtr + 16#64) 1#64))
            fsteps_straight; dsimp only; refine wp_st_imm hstL1 ?_; fsteps_straight
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨stS, ar8, Q2sc, X3.den.nvars, alD, alQ7, dD, dQ7, _, hwfS, hwf8a,
              by fperm hPreSetD, ?_⟩
            dsimp only; intro ok2 ar9 alD9 dD9 m19 hok2 hwf9a hExt89a hCons89a hNoR2
            have hExt79a := ArenaState.Extends.trans hExt78a hExt89a
            have hConsND : ar7.Conserves ar9 (fun k => dN k ∨ dD k) (fun k => dN8 k ∨ dD9 k) :=
              arena_conserves_trans_dom hExt78a hExt89a hwf9a hConsN
                (arena_conserves_pair_right hCons89a)
            have hNeDQ' : xPtr + 40 ≠ qPtr := hNeDQ
            refine ⟨fun h1 hm19 => ?_, fun h0 hm19 => ?_⟩
            · subst h1; fsteps_straight;
              have hm19a := fmpzMpolyUnaryCapPost_disj_q (m := m19) hNeDQ' (by fperm hm19)
              exact hJ 1#64 m19 ⟨ar9, csN8.length, alD9, dN8, dD9, Or.inr rfl,
                hwf9a, hExt79a, hConsND, fun hhr => by
                  have ⟨hNroom, hDroom⟩ := hhr1 hhr
                  have ⟨_, har8Eq, hdN8Eq, hcsEq, _⟩ := hNoR1 (by rw [hcsNLen]; simpa using hNroom)
                  subst ar8; subst dN8; subst csN8
                  have ⟨_, har9Eq, hdD9Eq,
                        halD9Eq⟩ := hNoR2 (Or.inr ⟨by rw [hNvEq, hQ2nv, hPDnv], hDroom⟩)
                  subst ar9; subst dD9; subst alD9
                  exact ⟨rfl, rfl, rfl, rfl, hcsNLen, rfl⟩,
                fun _ => by fperm hm19a, fun h => absurd h (by decide)⟩
            · subst h0; fsteps_straight;
              have hm19a := fmpzMpolyUnaryCapFail_disj_q (m := m19) hNeDQ' (by fperm hm19)
              have hNSl :=
                fmpzMpolyAtCap_to_slotCap_wd
                  (by fperm hm19a : (WithDom (FmpzMpolyAtCap stS xPtr _ csN8.length) dN8 ⋆
                        _) m19)
              exact hJ 0#64 m19 ⟨ar9, csN8.length, alD9, dN8, dD9, Or.inl rfl,
                hwf9a, hExt79a, hConsND, fun hhr => by
                  have ⟨hNroom, hDroom⟩ := hhr1 hhr
                  have ⟨_, har8Eq, _, _, _⟩ := hNoR1 (by rw [hcsNLen]; simpa using hNroom)
                  subst ar8
                  have ⟨h1, _⟩ := hNoR2 (Or.inr ⟨by rw [hNvEq, hQ2nv, hPDnv], hDroom⟩)
                  exact absurd h1 (by decide),
                fun h => absurd h (by decide), fun _ => by fperm hNSl⟩)
          (fun Jez hJez => ?_)
        fbranch hnvPos hnvZ
        · dsimp only [lift2]
          have hldEN8 : loadVal (storeMem m16 i64 (cN8 + 0#64 * 8#64) rn) i64 (xPtr + 8#64) =
            some eN8 :=
            loadVal_cell64 (by fperm hm16a)
          have h1e : X3.num.nvars ≤ esN8.length := by
            rw [hes8Len]; calc X3.num.nvars = 1 * X3.num.nvars := (Nat.one_mul _).symm
              _ ≤ csN8.length * X3.num.nvars := Nat.mul_le_mul_right _ (by simpa using h1le)
          fsteps_straight; refine wp_ld hldEN8 ?_
          refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
          exact q_canon_exp_zero_spec (hnvNat.trans hX3nv.symm) h1e (by fperm hm16a)
            fun m17 hm17 => by fsteps_straight; exact hJez m17 (by fperm hm17)
        · have hnv0 : X3.num.nvars = 0 := by
            have h : (BitVec.ofNat 64 X0.num.nvars).toNat ≤ 0 := by simpa using hnvZ
            rw [hnvNat] at h; rw [hX3nv]; exact Nat.eq_zero_of_le_zero h
          exact hJez _ (by
            rw [show List.replicate X3.num.nvars 0#32 ++ esN8.drop X3.num.nvars = esN8 from by
              simp only [hnv0, List.replicate_zero, List.drop_zero, List.nil_append]]
            fperm hm16a)
      · subst dN8; fguard; fsteps_straight
        have hDSl := fmpzMpolyAtCap_to_slotCap_wd
          (by fperm hm16 : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆ _) m16)
        have hNSl := withDom_mono_pred (P' := FmpzMpolySlotCap xPtr alN)
          (fun _ hb => fmpzMpolyBufAt_to_slotCap hcsNLen hb)
          (by fperm hDSl : (WithDom
            (FmpzMpolyBufAt xPtr X3.num.nvars X3.num.terms.length csN esN) dN ⋆ _) m16)
        exact hJ 0#64 m16 ⟨ar8, alN, alD, dN, dD, Or.inl rfl, hwf8a, hExt78a, hConsN,
          fun hhr => absurd (hNoR1 (by rw [hcsNLen]; simpa using (hhr1 hhr).1)).1 (by decide),
          fun h => absurd h (by decide), fun _ => by fperm hNSl⟩
  · fsteps_straight; refine wp_ld hldAlN ?_
    fbranch hgeN hltN
    · fsteps_straight; refine wp_ld hldAlD ?_; fsteps_straight; refine wp_ld hldLQ' ?_
      fbranch hgeD hltD
      · exact hJ 1#64 mSc ⟨rfl, Or.inr rfl, fun _ =>
          ⟨by rw [halNNat] at hgeN; simpa using hgeN,
           by rw [halDNat, hLenEq, hQ2LenNat] at hgeD; rw [hLenEq]; exact hgeD⟩⟩
      · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩

set_option maxRecDepth 2048 in
theorem q_canon_branch5b_wp_rel (Rel : FmpzMpolyQ → FmpzMpolyQ → Prop)
    {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 st9 : PoolState} {ar ar7 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q2 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ7 : Nat}
    {dN dD dPn4 dPd5 dQ7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m15 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hdrd : BigInt.Denotes st5 rd rdVal)
    (hPDnv : PD.nvars = X3.den.nvars) (hQ2nv : Q2.nvars = PD.nvars)
    (hRel5b : mpolyIsCanonical Q2 →
      let Q2sc := mpolyScaleSpec rdVal Q2
      Q2sc.terms ≠ [] ∧ (mpolyConst X3.num.nvars rnVal).terms ≠ [] ∧
      (mpolyQIsCanonical ⟨mpolyConst X3.num.nvars rnVal, Q2sc⟩ →
        Rel ⟨mpolyConst X3.num.nvars rnVal, Q2sc⟩ X0) ∧
      ((match Q2sc.terms with | t :: _ => t.coeff < 0 | [] => False) →
        let XF : FmpzMpolyQ := ⟨mpolyNeg (mpolyConst X3.num.nvars rnVal), mpolyNeg Q2sc⟩
        mpolyQIsCanonical XF ∧ Rel XF X0))
    (hwf9 : st9.Wf) (hExt57 : st5.Extends st7) (hExt78 : st7.Extends st8)
    (hExt89 : st8.Extends st9) (hExt09 : st.Extends st9)
    (hwf7a : ar7.Wf) (hExt07a : ar.clearRetired.Extends ar7)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False) (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k))
    (hNeQPn : qPtr ≠ pn) (hNeQPd : qPtr ≠ pd) (hNePnPd : pn ≠ pd)
    (hm15 : (MpolyCtxPtrs ctx pool arena st9 ar7 ⋆
      FmpzMpolyBinCapPost st9 qPtr pd pn PD PN Q2 alQ7 alPd5 alPn4 dQ7 dPd5 dPn4 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st8 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st8 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m15)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewFail : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5bExpr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m15 := by
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt59 := PoolState.Extends.trans hExt57 (PoolState.Extends.trans hExt78 hExt89)
  dsimp only [qcBranch5bExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  have hm15p :=
    fmpzMpolyBinCapPost_disj_q (m := m15) hNeQPd hNeQPn hNePnPd.symm (by fperm hm15)
  have hm15a :=
    mpolyCtxPtrs_unpack (by fperm hm15p : (MpolyCtxPtrs ctx pool arena st9 ar7 ⋆ _) m15)
  have hN15 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt89 ha)
    (by fperm hm15a : (WithDom (FmpzMpolyAtCap st8 xPtr X3.num alN) dN ⋆ _) m15)
  have hD15 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt89 ha)
    (by fperm hN15 : (WithDom (FmpzMpolyAtCap st8 (xPtr + 40#64) X3.den alD) dD ⋆ _) m15)
  have hcanQ2 : mpolyIsCanonical Q2 := by
    rcases sep_iff.mp (by fperm hD15 : (WithDom (FmpzMpolyAtCap st9 qPtr Q2 alQ7) dQ7 ⋆
          _) m15)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cQ2, eQ2, hsQ2, cTailQ2, eTailQ2, hlenEQ2, hu32Q2, hnvQ2Lt, hlenQ2,
      halQ2, hltQ2, hetQ2, _, hdenQ2, hDQ2, hflQ2⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by fperm hD15 : (WithDom (FmpzMpolyAtCap st9 qPtr Q2 alQ7) dQ7 ⋆ _) m15))
  have hQ2LenNat : (BitVec.ofNat 64 Q2.terms.length).toNat = Q2.terms.length := by
    have hlt := Nat.lt_of_le_of_lt (hlenQ2 ▸ halQ2 ▸ Nat.le_add_right _ _) hltQ2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  have hQ2scDir := mpolyScale_direct_nz hcanQ2 (Int.ne_of_gt hrdPos)
  let Q2sc := mpolyScaleSpec rdVal Q2
  have hcanQ2sc := mpolyScale_isCanonical rdVal (fun t ht => (hcanQ2.1 t ht).2)
  obtain ⟨hQ2scNe, hNum2Ne, hPosRel, hNegRel⟩ := hRel5b hcanQ2
  -- Scale q by rd in-place
  fwhile_vars (μ := fun i => Q2.terms.length - i.toNat)
    (inv := fun i mSc =>
      ∃ (stS : PoolState) (csS : List (BitVec 64)),
        i.toNat ≤ Q2.terms.length ∧ csS.length = Q2.terms.length ∧
        stS.Wf ∧ st9.Extends stS ∧
        BigIntListDenotes stS (csS.take i.toNat)
          ((Q2.terms.take i.toNat).map fun t => rdVal * t.coeff) ∧
        BigIntListDenotes stS (csS.drop i.toNat)
          ((Q2.terms.drop i.toNat).map (·.coeff)) ∧
        (cell64 qPtr cQ2 ⋆ cell64 (qPtr + 8#64) eQ2 ⋆
         cell64 (qPtr + 16#64) (BitVec.ofNat 64 Q2.terms.length) ⋆
         cell64 (qPtr + 24#64) (BitVec.ofNat 64 alQ7) ⋆
         cell64 (qPtr + 32#64) (BitVec.ofNat 64 Q2.nvars) ⋆
         array64 cQ2 (csS ++ cTailQ2) ⋆
         array (t := i32) eQ2 (mpolyEncodeExps Q2.terms ++ eTailQ2) ⋆
         FlintArenaAt arena ar7 ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
         WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
         WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
         WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mSc)
  · rintro ⟨stS, csS, hiLe, hcsLen, hwfS, hExt9S, hdPre, hdPost, hmSc⟩
    have hExt5S := PoolState.Extends.trans hExt59 hExt9S
    have hExt0S := PoolState.Extends.trans hExt09 hExt9S
    have hldLQ : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q2.terms.length) :=
      loadVal_cell64 (by fperm hmSc)
    refine wp_join0 (fun mSc' => mSc' = mSc ∧ (i.toNat = Q2.terms.length ∨ rdVal = 1))
      (fun _ mSc' ⟨hmEq, hDone⟩ => ?_) (fun Jsc hJsc => ?_)
    · rcases hmEq.symm with rfl; fsteps_straight
      have hdenFull : BigIntListDenotes stS csS (Q2sc.terms.map (·.coeff)) := by
        dsimp only [Q2sc]; rw [hQ2scDir, List.map_map]
        rcases hDone with hiEq | hrd1
        · rw [hiEq, List.take_of_length_le (Nat.le_of_eq hcsLen), List.take_length] at hdPre
          exact hdPre
        · rw [← List.take_append_drop i.toNat csS, ← List.take_append_drop i.toNat Q2.terms,
              List.map_append]
          refine BigIntListDenotes.append hdPre (by simpa [hrd1, Function.comp_def] using hdPost)
      have hEncEq : mpolyEncodeExps Q2sc.terms = mpolyEncodeExps Q2.terms := by
        dsimp only [Q2sc]; rw [hQ2scDir]; unfold mpolyEncodeExps; simp [List.flatMap_map]
      have hLenEq : Q2sc.terms.length = Q2.terms.length := by dsimp only [Q2sc]; rw [hQ2scDir]; simp
      have hNvEq : Q2sc.nvars = Q2.nvars := by dsimp only [Q2sc]; rw [hQ2scDir]
      have hu32Sc : mpolyExpsU32 Q2sc.terms := by
        dsimp only [Q2sc]; rw [hQ2scDir]; intro u hu; simp only [List.mem_map] at hu
        rcases hu with ⟨t, ht, rfl⟩; exact hu32Q2 t ht
      have hQscPack := fmpzMpolyAtCap_withDom_pack (m := mSc) (D := dQ7)
        (p := qPtr) (cPtr := cQ2) (ePtr := eQ2) (P := Q2sc) (alloc := alQ7)
        (hs := csS) (cTail := cTailQ2) (eTail := eTailQ2)
        hcanQ2sc hu32Sc (by rw [hNvEq]; exact hnvQ2Lt) (by rw [hLenEq]; exact hcsLen)
        (by rw [hcsLen, ← hlenQ2]; exact halQ2) hltQ2 (by rw [hNvEq]; exact hetQ2)
        hdenFull (by intro k; rw [hDQ2 k, hNvEq])
        (by rw [hLenEq, hNvEq, hEncEq]; fperm hmSc)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltN_, _, _, _, _, hflNs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by fperm hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc))
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltD_, _, _, _, _, hflDs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by fperm hQscPack : (WithDom (FmpzMpolyAtCap stS (xPtr +
            40#64) X3.den alD) dD ⋆ _) mSc))
      have halNNat : (BitVec.ofNat 64 alN).toNat = alN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hltN_ (by decide))]
      have halDNat : (BitVec.ofNat 64 alD).toNat = alD := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hltD_ (by decide))]
      have hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN) :=
        loadVal_cell64 (by fperm hflNs)
      have hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD) := by
        rw [← hp64]; exact loadVal_cell64 (by fperm hflDs)
      have hldLQ' : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q2sc.terms.length) := by
        rw [hLenEq]; exact hldLQ
      exact q_canon_branch5b_write_wp Rel hFit hExpZero hSet hIsNeg hNeg (pn := pn) (pd := pd)
        (PN := PN) (alPn4 := alPn4) (alPd5 := alPd5) (alQ7 := alQ7) hwfSt hwfAr hX0nv hX0Dne hnvLt
        hX3nv hX3can hX3ne hrnPos hrdPos hdrn hQ2nv hPDnv hQ2LenNat hLenEq hNvEq hcanQ2sc hQ2scNe
        hNum2Ne hPosRel hNegRel hwfS hExt09 hExt9S hwf7a hExt07a hCons07a halNNat halDNat
        hldAlN hldAlD hldLQ' (by fperm hQscPack) hExt59 hFailNow hOkNow hRewOk
    · fsteps_straight
      fsteps_straight; refine wp_ld hldLQ ?_
      fbranch hiLt hiGe
      · rw [hQ2LenNat] at hiLt
        fbranch hrdNe1 hrdEq1
        · have hldCQ : loadVal mSc i64 qPtr = some cQ2 := loadVal_cell64 (by fperm hmSc)
          have hiLtCs : i.toNat < csS.length := hcsLen.symm ▸ hiLt
          have hiLtApp : i.toNat < (csS ++ cTailQ2).length := by
            rw [List.length_append]; exact Nat.lt_of_lt_of_le hiLtCs (Nat.le_add_right _ _)
          have halEqQ2 : Q2.terms.length + cTailQ2.length = alQ7 := hlenQ2 ▸ halQ2
          have hldCi : loadVal mSc i64 (cQ2 + i * 8#64) = some (csS[i.toNat]'hiLtCs) := by
            have h := array64_load_idx_mp (m := mSc) (a := cQ2) (xs := csS ++ cTailQ2) (i := i)
              hiLtApp (by fperm hmSc)
            rw [List.getElem_append_left hiLtCs] at h; exact h
          have hdCi : BigInt.Denotes stS (csS[i.toNat]'hiLtCs) (Q2.terms[i.toNat]'hiLt).coeff :=
            by
            have h := BigIntListDenotes.getElem hdPost 0
              (by rw [List.length_drop]; exact Nat.sub_pos_of_lt hiLtCs)
              (by rw [List.length_map, List.length_drop]; exact Nat.sub_pos_of_lt hiLt)
            simpa [List.getElem_drop, List.getElem_map] using h
          fsteps_straight; refine wp_ld hldCQ ?_; fsteps_straight; refine wp_ld hldCi ?_
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stS, (Q2.terms[i.toNat]'hiLt).coeff, rdVal, _, hwfS, hdCi,
            BigInt.Denotes.mono hExt5S hdrd,
            by fperm hmSc, ?_⟩
          dsimp only; intro sc stS1 mSc1 hwfS1 hExtSS1 hscRes hmSc1
          have hExt0S1 := PoolState.Extends.trans hExt0S hExtSS1
          fbranch hsc0 hscNz
          · have h0 :=
              fmpzMpolyBufAt_withDom_pack (m := mSc1) (p := qPtr) (cPtr := cQ2) (ePtr := eQ2)
              (nv := Q2.nvars) (n := Q2.terms.length) (cs := csS ++ cTailQ2)
              (es := mpolyEncodeExps Q2.terms ++ eTailQ2) (D := dQ7)
              (by rw [List.length_append, hcsLen]; exact Nat.le_add_right _ _)
              (by rw [List.length_append, hcsLen, halEqQ2]; exact hltQ2) hnvQ2Lt
              (by rw [List.length_append, mpolyEncodeExps_length hlenEQ2, hetQ2,
                List.length_append, hcsLen, ← Nat.add_mul])
              (by intro k; rw [hDQ2 k, List.length_append, hcsLen,
                List.length_append, mpolyEncodeExps_length hlenEQ2, hetQ2, ← Nat.add_mul,
                halEqQ2])
              (by rw [List.length_append, hcsLen, halEqQ2]; fperm hmSc1)
            have h5 :=
              memDom_merge3_wd (by fperm h0 : (WithDom _ dQ7 ⋆
                    WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                      WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mSc1)
            have h6 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by fperm h5 : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc1)
            have h7 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by fperm h6 : (WithDom (FmpzMpolyAtCap stS (xPtr +
                  40#64) X3.den alD) dD ⋆ _) mSc1)
            exact hRewFail stS1 ar7 _ alN alD mSc1 hwfS1 hExt0S1 hwf7a hExt07a hCons07a
              (by fperm h7)
          · have hdsc : BigInt.Denotes stS1 sc (rdVal * (Q2.terms[i.toNat]'hiLt).coeff) := by
              rw [Int.mul_comm]; exact hscRes.elim (fun h => absurd h hscNz) id
            have hldCQ1 : loadVal mSc1 i64 qPtr = some cQ2 :=
              loadVal_cell64 (by fperm hmSc1)
            obtain ⟨hstSc, hmSc2⟩ := array64_store_idx_mp (i := i) (v := sc)
              hiLtApp (by fperm hmSc1 : (array64 cQ2 (csS ++ cTailQ2) ⋆ _) mSc1)
            rw [List.set_append_left (h := hiLtCs)] at hmSc2
            have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
              qc_bv_add1_lt hiLt (Nat.lt_of_le_of_lt (hlenQ2 ▸ halQ2 ▸ Nat.le_add_right _ _) hltQ2)
            fsep_apply! [mpolyAtCap_wd_mono hExtSS1] at hmSc2
            fsteps_straight; refine wp_ld hldCQ1 ?_; fsteps_straight; dsimp only
            refine wp_st hstSc ?_; fsteps_straight
            have hStepD := qc_scale_step_denotes hExtSS1 hcsLen hiLt hdPre hdPost hdsc
            exact hBack (i + 1#64) _
              (by rw [hi1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _))
              ⟨stS1, csS.set i.toNat sc, by rw [hi1]; exact hiLt,
              by simp [hcsLen], hwfS1, PoolState.Extends.trans hExt9S hExtSS1,
              by rw [hi1]; exact hStepD.1, by rw [hi1]; exact hStepD.2, by fperm hmSc2⟩
        · have hrd1 : rdVal = 1 :=
            (BigInt.Denotes.eq_three_iff (BigInt.Denotes.mono
              hExt5S hdrd)).mp hrdEq1
          exact hJsc mSc ⟨rfl, Or.inr hrd1⟩
      · rw [hQ2LenNat] at hiGe; exact hJsc mSc ⟨rfl, Or.inl (Nat.le_antisymm hiLe hiGe)⟩
  · fsteps_straight
    exact hJ 0#64 m15 ⟨st9, hsQ2, Nat.zero_le _, hlenQ2, hwf9,
      PoolState.Extends.refl st9, by simp [BigIntListDenotes],
      by simpa using hdenQ2, by fperm hflQ2⟩

theorem q_canon_branch5b_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 st9 : PoolState} {ar ar7 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q2 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ7 : Nat}
    {dN dD dPn4 dPd5 dQ7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m15 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hdrd : BigInt.Denotes st5 rd rdVal)
    (hcanPN : mpolyIsCanonical PN) (hcanPD : mpolyIsCanonical PD)
    (hPNnv : PN.nvars = X3.num.nvars) (hPDnv : PD.nvars = X3.den.nvars)
    (hScN : mpolyScaleSpec rnVal PN = X3.num) (hScD : mpolyScaleSpec rdVal PD = X3.den)
    (hQ2nv : Q2.nvars = PD.nvars) (hMul2 : mpolyMul Q2 PN = PD)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den) (hX3eq : mpolyQEquiv X3 X0)
    (hwf9 : st9.Wf) (hExt57 : st5.Extends st7) (hExt78 : st7.Extends st8)
    (hExt89 : st8.Extends st9) (hExt09 : st.Extends st9)
    (hwf7a : ar7.Wf) (hExt07a : ar.clearRetired.Extends ar7)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False) (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k))
    (hNeQPn : qPtr ≠ pn) (hNeQPd : qPtr ≠ pd) (hNePnPd : pn ≠ pd)
    (hm15 : (MpolyCtxPtrs ctx pool arena st9 ar7 ⋆
      FmpzMpolyBinCapPost st9 qPtr pd pn PD PN Q2 alQ7 alPd5 alPn4 dQ7 dPd5 dPn4 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st8 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st8 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m15)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → mpolyQEquiv XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewFail : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → mpolyQEquiv XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5bExpr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m15 :=
  q_canon_branch5b_wp_rel mpolyQEquiv hMulOom hFit hExpZero hSet hIsNeg hNeg hwfSt hwfAr hX0nv
    hX0Dne hnvLt hX3nv hX3can hX3ne hrnPos hrdPos hdrn hdrd hPDnv hQ2nv
    (fun hcanQ2 => by
      have hcanQ2sc := mpolyScale_isCanonical rdVal (fun t ht => (hcanQ2.1 t ht).2)
      have hQ2scNv : (mpolyConst X3.num.nvars rnVal).nvars = (mpolyScaleSpec rdVal Q2).nvars := by
        have hdir := mpolyScale_direct_nz hcanQ2 (Int.ne_of_gt hrdPos)
        rw [mpolyConst_nvars, hdir, hQ2nv, hPDnv]; exact hX3can.1
      obtain ⟨hQ2scNe, hNum2Ne, hEq5b⟩ := mpolyQEquiv_divexact_pd_pn hX3can hX3ne hrnPos hrdPos
        hcanPN hcanPD hcanQ2 hPNnv (hPDnv.trans hX3can.1.symm)
          (by rw [hQ2nv, hPDnv]; exact hX3can.1.symm) hScN hScD hMul2
      refine ⟨hQ2scNe, hNum2Ne,
        fun hCanPos => mpolyQCanon_equiv_step hX3can hCanPos hX0NL hX0DL hX0nv hEq5b hX3eq,
        fun hnegLead => ?_⟩
      have hCanNeg := mpolyQIsCanonical_neg_of_neg_lead hQ2scNv
        (mpolyConst_isCanonical _ rnVal) hcanQ2sc hNum2Ne hQ2scNe hnegLead
      have hEqNeg := mpolyQEquiv_neg_both
        (fun t ht => ((mpolyConst_isCanonical _ rnVal).1 t ht).2)
        (fun t ht => (hcanQ2sc.1 t ht).2) hQ2scNv
      have hEqAll := mpolyQEquiv_trans
        (fun t ht => (hCanNeg.2.1.1 t ht).2) (fun t ht => (hCanNeg.2.2.1.1 t ht).2) hCanNeg.1
        (fun t ht => ((mpolyConst_isCanonical _ rnVal).1 t ht).2)
        hcanQ2sc hQ2scNv hQ2scNe
        (fun t ht => (hX3can.2.1.1 t ht).2) (fun t ht => (hX3can.2.2.1.1 t ht).2) hX3can.1
        hEqNeg hEq5b
      exact ⟨hCanNeg, mpolyQCanon_equiv_step hX3can hCanNeg hX0NL hX0DL hX0nv hEqAll hX3eq⟩)
    hwf9 hExt57 hExt78 hExt89 hExt09 hwf7a hExt07a hCons07a hNeQPn hNeQPd hNePnPd hm15
    hFailNow hOkNow hRewFail hRewOk

private theorem q_canon_phase3_getRow {nv : Nat} {v : BitVec 64} {mv : Mem 64}
    (hnvNat : (BitVec.ofNat 64 nv).toNat = nv) (hvLt : v.toNat < nv)
    (P : FmpzMpoly) (ePtr : BitVec 64) (al : Nat) (eTail : List (BitVec 32))
    (R' : Mem 64 → Prop)
    (hPnv : P.nvars = nv) (hPE : ∀ t ∈ P.terms, t.exp.length = P.nvars)
    (hPle : P.terms.length ≤ al) (hesL : (mpolyEncodeExps P.terms ++ eTail).length = al * nv)
    (hby : 4 * (al * nv) < 2 ^ 64)
    (hArr : (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R') mv)
    (idx : BitVec 64) (hi : idx.toNat < P.terms.length) :
    loadVal mv i32 (ePtr + (idx * BitVec.ofNat 64 nv + v) * 4#64) =
      some (BitVec.ofNat 32 ((P.terms[idx.toNat]'hi).exp.getD v.toNat 0)) := by
  have h1 : (idx.toNat + 1) * nv ≤ al * nv := Nat.mul_le_mul_right _ (Nat.le_trans hi hPle)
  have hsum : idx.toNat * nv + nv = (idx.toNat + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hidxLt : idx.toNat * nv + v.toNat < al * nv :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hvLt _) (hsum.symm ▸ h1)
  have halnv64 : al * nv < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hby
  have hidxBv : (idx * BitVec.ofNat 64 nv + v).toNat = idx.toNat * nv + v.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hnvNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hidxLt) halnv64),
      Nat.mod_eq_of_lt (Nat.lt_trans hidxLt halnv64)]
  have hld := array32_load_idx (i := idx * BitVec.ofNat 64 nv + v)
    (by rw [hidxBv, hesL]; exact hidxLt) hArr
  rw [hld]; congr 1
  have hrow := mpolyEncodeExps_row (eTail := eTail) hPE idx.toNat hi
  have h1' := congrArg (·[v.toNat]?) hrow
  rw [List.getElem?_take_of_lt (by rw [hPnv]; exact hvLt), List.getElem?_drop,
    List.getElem?_eq_getElem (by rw [hPnv, hesL]; exact hidxLt), List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hPE _ (List.getElem_mem hi), hPnv]; exact hvLt)] at h1'
  injection h1' with h2'
  have h2'' : (mpolyEncodeExps P.terms ++ eTail)[(idx * BitVec.ofNat 64 nv + v).toNat]'
      (by rw [hidxBv, hesL]; exact hidxLt) =
      BitVec.ofNat 32 ((P.terms[idx.toNat]'hi).exp[v.toNat]'
        (by rw [hPE _ (List.getElem_mem hi), hPnv]; exact hvLt)) := by
    simpa only [hidxBv, hPnv] using h2'
  rw [h2'']; congr 1
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hPE _ (List.getElem_mem hi), hPnv]; exact hvLt)]

private theorem qc_exp_idx_info {i v : BitVec 64} {n al nv : Nat}
    (hiLt : i.toNat < n) (hnAl : n ≤ al) (hal56 : al < 2 ^ 56)
    (hvLt : v.toNat < nv) (hnvNat : (BitVec.ofNat 64 nv).toNat = nv)
    (hbytes : 4 * (al * nv) < 2 ^ 64) :
    (i + 1#64).toNat = i.toNat + 1 ∧
    (i * BitVec.ofNat 64 nv + v).toNat = i.toNat * nv + v.toNat ∧
    i.toNat * nv + v.toNat < al * nv ∧
    (i.toNat + 1) * nv ≤ al * nv := by
  have h1 : (i.toNat + 1) * nv ≤ al * nv := Nat.mul_le_mul_right _ (Nat.le_trans hiLt hnAl)
  have hsum : i.toNat * nv + nv = (i.toNat + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hidxLt : i.toNat * nv + v.toNat < al * nv :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hvLt _) (hsum.symm ▸ h1)
  have halnv64 : al * nv < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hbytes
  have hmul64 : i.toNat * nv < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hidxLt) halnv64
  refine ⟨qc_bv_add1_lt hiLt (Nat.lt_of_le_of_lt hnAl hal56), ?_, hidxLt, h1⟩
  rw [BitVec.toNat_add, BitVec.toNat_mul, hnvNat, Nat.mod_eq_of_lt hmul64,
    Nat.mod_eq_of_lt (Nat.lt_trans hidxLt halnv64)]

private theorem q_canon_phase3_exp_toNat {P : FmpzMpoly} {nv : Nat} {v : BitVec 64}
    (hPnv : P.nvars = nv) (hvLt : v.toNat < nv)
    (hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars)
    (hu32 : ∀ t ∈ P.terms, ∀ e ∈ t.exp, e < 2 ^ 32)
    (idx : Nat) (hi : idx < P.terms.length) :
    (BitVec.ofNat 32 ((P.terms[idx]'hi).exp.getD v.toNat 0)).toNat =
      (P.terms[idx]'hi).exp.getD v.toNat 0 := by
  have ht := hu32 _ (List.getElem_mem hi)
  have hlt32 : (P.terms[idx]'hi).exp.getD v.toNat 0 < 2 ^ 32 := by
    have hmem : (P.terms[idx]'hi).exp.getD v.toNat 0 ∈ (P.terms[idx]'hi).exp := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlenE _ (List.getElem_mem hi), hPnv]; exact hvLt)]
      exact List.getElem_mem _
    exact ht _ hmem
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]

set_option maxRecDepth 2048 in
theorem q_canon_phase3_wp_rel (Rel : FmpzMpolyQ → FmpzMpolyQ → Prop)
    {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx pool arena xPtr : Val i64} {Jsh : Cont []}
    {st5 : PoolState} {ar : ArenaState} {X0 X2 : FmpzMpolyQ}
    {rnVal rdVal : Int} {alN alD : Nat} {dN dD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (_hX0nv : X0.num.nvars = X0.den.nvars) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX2nv : X2.num.nvars = X0.num.nvars) (hX2can : mpolyQIsCanonical X2)
    (hX2ne : X2.num.terms ≠ []) (hX2eq : Rel X2 X0)
    (hShiftStep : ∀ (Xv : FmpzMpolyQ) (v m : Nat),
      mpolyQIsCanonical Xv → v < Xv.num.nvars →
      (∀ t ∈ Xv.num.terms, m ≤ t.exp.getD v 0) → (∀ t ∈ Xv.den.terms, m ≤ t.exp.getD v 0) →
      let Xv' : FmpzMpolyQ := ⟨mpolyShiftCoord Xv.num v m, mpolyShiftCoord Xv.den v m⟩
      mpolyQIsCanonical Xv' → Rel Xv X0 → Rel Xv' X0)
    (hdvdN2 : ∀ t ∈ X2.num.terms, rnVal ∣ t.coeff)
    (hdvdD2 : ∀ t ∈ X2.den.terms, rdVal ∣ t.coeff)
    (hm5 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
          FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolyAtCap st5 xPtr X2.num alN) dN ⋆
      WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X2.den alD) dD ⋆ R) m5)
    (hJsh : ∀ m6,
      (∃ X3 : FmpzMpolyQ,
        X3.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical X3 ∧ X3.num.terms ≠ [] ∧
        Rel X3 X0 ∧
        (∀ t ∈ X3.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ X3.den.terms, rdVal ∣ t.coeff) ∧
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆
         WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆ R) m6) → Jsh () m6) :
    wp Γ Q X (qcPhase3Expr xPtr (BitVec.ofNat 64 X0.num.nvars) Jsh) m5 := by
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [qcPhase3Expr, qcAfterPhase2, qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry,
    qcEGrp2Body, qcECall64, qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise,
    fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fbranch hnvPos hnvZ
  · have hnvGt0 : 0 < X0.num.nvars := by rw [← hnvNat]; exact hnvPos
    fwhile_vars (μ := fun v => X0.num.nvars - v.toNat)
      (inv := fun v mv =>
        ∃ Xv : FmpzMpolyQ,
          v.toNat ≤ X0.num.nvars ∧ Xv.num.nvars = X0.num.nvars ∧
          mpolyQIsCanonical Xv ∧ Xv.num.terms ≠ [] ∧ Rel Xv X0 ∧
          (∀ t ∈ Xv.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ Xv.den.terms, rdVal ∣ t.coeff) ∧
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
            FlintArenaAt arena ar ⋆
           WithDom (FmpzMpolyAtCap st5 xPtr Xv.num alN) dN ⋆
           WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) Xv.den alD) dD ⋆ R) mv)
    · rintro ⟨Xv, hvLe, hXvnv, hXvcan, hXvne, hXveq, hdvdNv, hdvdDv, hmv⟩
      have hBackV := hBack
      fbranch hvLt hvGe
      · rw [hnvNat] at hvLt
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hvLt hnvLt)]
        obtain ⟨cN, eN, hsN, cTailN, eTailN, hlenEN, hu32N, hnvNLt, hlenN, halN, hltN,
            hetN, hbytesN, hdenN, hDN, hflN⟩ :=
          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
            (by fperm hmv : (WithDom (FmpzMpolyAtCap st5 xPtr Xv.num alN) dN ⋆ _) mv))
        obtain ⟨cD, eD, hsD, cTailD, eTailD, hlenED, hu32D, hnvDLt, hlenD, halD, hltD,
            hetD, hbytesD, hdenD, hDD, hflD⟩ :=
          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
            (by fperm hflN : (WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) Xv.den alD) dD ⋆
                  _) mv))
        have hXvDnv : Xv.den.nvars = X0.num.nvars := hXvcan.1.symm.trans hXvnv
        have hesNLen : (mpolyEncodeExps Xv.num.terms ++ eTailN).length = alN * X0.num.nvars := by
          rw [List.length_append, mpolyEncodeExps_length hlenEN, hetN, ← Nat.add_mul,
            ← hlenN, halN, hXvnv]
        have hesDLen : (mpolyEncodeExps Xv.den.terms ++ eTailD).length = alD * X0.num.nvars := by
          rw [List.length_append, mpolyEncodeExps_length hlenED, hetD, ← Nat.add_mul,
            ← hlenD, halD, hXvDnv]
        have hNLenNat : (BitVec.ofNat 64 Xv.num.terms.length).toNat = Xv.num.terms.length := by
          have hlt := Nat.lt_of_le_of_lt (hlenN ▸ halN ▸ Nat.le_add_right _ _) hltN
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
        have hDLenNat : (BitVec.ofNat 64 Xv.den.terms.length).toNat = Xv.den.terms.length := by
          have hlt := Nat.lt_of_le_of_lt (hlenD ▸ halD ▸ Nat.le_add_right _ _) hltD
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
        have hNPos : 0 < Xv.num.terms.length := by
          cases h : Xv.num.terms with | nil => exact absurd h hXvne | cons _ _ => simp
        have hDPos : 0 < Xv.den.terms.length := by
          cases h : Xv.den.terms with | nil => exact absurd h hXvcan.2.2.2.1 | cons _ _ => simp
        have hldEN : loadVal mv i64 (xPtr + 8#64) = some eN :=
          loadVal_cell64 (by fperm hflD)
        have hldED : loadVal mv i64 (xPtr + 48#64) = some eD := by
          rw [← hp48]; exact loadVal_cell64 (by fperm hflD)
        have hldLenN : loadVal mv i64 (xPtr + 16#64) = some (BitVec.ofNat 64 Xv.num.terms.length) :=
          loadVal_cell64 (by fperm hflD)
        have hldLenD : loadVal mv i64 (xPtr + 56#64) = some (BitVec.ofNat 64 Xv.den.terms.length) :=
          by
          rw [← hp56]; exact loadVal_cell64 (by fperm hflD)
        have hgetRow := q_canon_phase3_getRow (nv := X0.num.nvars) (v := v) (mv := mv) hnvNat hvLt
        have hldE0 : loadVal mv i32 (eN + v * 4#64) =
            some (BitVec.ofNat 32 ((Xv.num.terms[0]'hNPos).exp.getD v.toNat 0)) := by
          have h := hgetRow Xv.num eN alN eTailN _ hXvnv hlenEN
            (hlenN ▸ halN ▸ Nat.le_add_right _ _) hesNLen
            (by rw [hXvnv] at hbytesN; exact hbytesN) (by fperm hflD) 0#64 hNPos
          simpa using h
        have hmin0Nat := q_canon_phase3_exp_toNat hXvnv hvLt hlenEN hu32N 0 hNPos
        refine ⟨eN, hldEN, BitVec.ofNat 32 ((Xv.num.terms[0]'hNPos).exp.getD v.toNat 0), hldE0, ?_⟩
        -- Inner loop 1: scan num.exps
        fwhile_vars (μ := fun _ i => Xv.num.terms.length - i.toNat)
          (inv := fun minE i m1 =>
            m1 = mv ∧ 1 ≤ i.toNat ∧
            ∃ hiLe : i.toNat ≤ Xv.num.terms.length,
            (∀ j (hj : j < i.toNat),
              minE.toNat ≤ (Xv.num.terms[j]'(Nat.lt_of_lt_of_le hj hiLe)).exp.getD v.toNat 0))
        · rintro ⟨hm1Eq, hiGe, hiLe, hminInv⟩; rcases hm1Eq.symm with rfl
          refine wp_join0 (fun m1' => m1' = mv ∧
              ∀ t ∈ Xv.num.terms, minE.toNat ≤ t.exp.getD v.toNat 0)
            (fun _ m1' ⟨hm1', hminNum⟩ => ?_) (fun Jm1 hJm1 => ?_)
          · rcases hm1'.symm with rfl; fsteps_straight
            -- Inner loop 2: scan den.exps
            fwhile_vars (μ := fun _ i => Xv.den.terms.length - i.toNat)
              (inv := fun minE2 i m2 =>
                m2 = mv ∧
                (∀ t ∈ Xv.num.terms, minE2.toNat ≤ t.exp.getD v.toNat 0) ∧
                ∃ hi2Le : i.toNat ≤ Xv.den.terms.length,
                (∀ j (hj : j < i.toNat),
                  minE2.toNat ≤ (Xv.den.terms[j]'(Nat.lt_of_lt_of_le hj hi2Le)).exp.getD v.toNat 0))
            · rintro ⟨hm2Eq, hminN2, hi2Le, hminD2⟩; rcases hm2Eq.symm with rfl
              refine wp_join0 (fun m2' => m2' = mv ∧
                  (∀ t ∈ Xv.num.terms, minE2.toNat ≤ t.exp.getD v.toNat 0) ∧
                  (∀ t ∈ Xv.den.terms, minE2.toNat ≤ t.exp.getD v.toNat 0))
                (fun _ m2' ⟨hm2', hminAllN, hminAllD⟩ => ?_) (fun Jm2 hJm2 => ?_)
              · rcases hm2'.symm with rfl; fsteps_straight
                -- `if (min_e > 0u)` shift both num and den!
                fjoin_vars (inv := fun iOut mv' =>
                  iOut = iOut ∧
                  ∃ Xv' : FmpzMpolyQ,
                    Xv'.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical Xv' ∧
                    Xv'.num.terms ≠ [] ∧ Rel Xv' X0 ∧
                    (∀ t ∈ Xv'.num.terms, rnVal ∣ t.coeff) ∧
                    (∀ t ∈ Xv'.den.terms, rdVal ∣ t.coeff) ∧
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
                     FlintArenaAt arena ar ⋆
                     WithDom (FmpzMpolyAtCap st5 xPtr Xv'.num alN) dN ⋆
                     WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) Xv'.den alD) dD ⋆ R) mv')
                · rintro ⟨_, Xv', h1, h2, h3, h4, h5, h6, hmv'⟩; fsteps_straight
                  exact hBackV (v + 1#64) mv'
                    (by rw [hv1]; exact Nat.sub_lt_sub_left hvLt (Nat.lt_succ_self _))
                    ⟨Xv', by rw [hv1]; exact hvLt, h1, h2, h3, h4, h5, h6, hmv'⟩
                · have hJsv := hJ
                  fbranch hmePos hmeZ
                  · -- Subtract minE2 from num.exps and den.exps!
                    fwhile_vars (μ := fun i => Xv.num.terms.length - i.toNat)
                      (inv := fun i mN =>
                        ∃ esN : List (BitVec 32),
                          i.toNat ≤ Xv.num.terms.length ∧ esN.length = alN * X0.num.nvars ∧
                          esN.take (i.toNat * X0.num.nvars) =
                            mpolyEncodeExps ((Xv.num.terms.take i.toNat).map fun t =>
                              ⟨t.coeff, mpolyExpSubCoord t.exp v.toNat minE2.toNat⟩) ∧
                          esN.drop (i.toNat * X0.num.nvars) =
                            mpolyEncodeExps (Xv.num.terms.drop i.toNat) ++ eTailN ∧
                          (cell64 xPtr cN ⋆ cell64 (xPtr + 8#64) eN ⋆
                           cell64 (xPtr + 16#64) (BitVec.ofNat 64 Xv.num.terms.length) ⋆
                           cell64 (xPtr + 24#64) (BitVec.ofNat 64 alN) ⋆
                           cell64 (xPtr + 32#64) (BitVec.ofNat 64 Xv.num.nvars) ⋆
                           array64 cN (hsN ++ cTailN) ⋆ array (t := i32) eN esN ⋆
                           cell64 (xPtr + 40#64) cD ⋆ cell64 (xPtr + 40#64 + 8#64) eD ⋆
                           cell64 (xPtr + 40#64 + 16#64) (BitVec.ofNat 64 Xv.den.terms.length) ⋆
                           cell64 (xPtr + 40#64 + 24#64) (BitVec.ofNat 64 alD) ⋆
                           cell64 (xPtr + 40#64 + 32#64) (BitVec.ofNat 64 Xv.den.nvars) ⋆
                           array64 cD (hsD ++ cTailD) ⋆
                           array (t := i32) eD (mpolyEncodeExps Xv.den.terms ++ eTailD) ⋆
                           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                           BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆ R) mN)
                    · rintro ⟨esN, hiLeN, hesNL, hprefN, hsuffN, hmN⟩
                      have hldLN : loadVal mN i64 (xPtr + 16#64) =
                          some (BitVec.ofNat 64 Xv.num.terms.length) :=
                            loadVal_cell64 (by fperm hmN)
                      fsteps_straight; refine wp_ld hldLN ?_
                      fbranch hiLtN hiGeN
                      · rw [hNLenNat] at hiLtN
                        have hnAlN : Xv.num.terms.length ≤ alN :=
                          hlenN ▸ halN ▸ Nat.le_add_right _ _
                        obtain ⟨hi1, hidxBv, hidxLt, _⟩ := qc_exp_idx_info hiLtN hnAlN hltN hvLt
                          hnvNat (hXvnv ▸ hbytesN)
                        have hidxEs : (i * BitVec.ofNat 64 X0.num.nvars + v).toNat < esN.length :=
                          by rw [hidxBv, hesNL]; exact hidxLt
                        have hldEN' : loadVal mN i64 (xPtr + 8#64) = some eN :=
                          loadVal_cell64 (by fperm hmN)
                        have hldOld := array32_load_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                          hidxEs (by fperm hmN : (array (t := i32) eN esN ⋆ _) mN)
                        obtain ⟨hstNew,
                              hmN1⟩ := array32_store_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                          (v := esN[(i * BitVec.ofNat 64 X0.num.nvars + v).toNat]'hidxEs - minE2)
                          hidxEs (by fperm hmN : (array (t := i32) eN esN ⋆ _) mN)
                        obtain ⟨_, hlen', hpref', hsuff'⟩ := mpolyEncodeExps_subCoord_step
                          (m := minE2.toNat) hiLtN hvLt (fun t ht => (hlenEN t ht).trans hXvnv)
                          hu32N (hminAllN _ (List.getElem_mem hiLtN)) hesNL hnAlN hprefN hsuffN
                        have hminEq : BitVec.ofNat 32 minE2.toNat = minE2 := by
                          rw [BitVec.ofNat_toNat]; simp
                        fsteps_straight; refine wp_ld hldEN' ?_
                        fsteps_straight; refine wp_ld hldEN' ?_
                        fsteps_straight; refine wp_ld32 hldOld ?_; fsteps_straight; dsimp only
                        refine wp_st32 hstNew ?_; fsteps_straight
                        let esN1 := esN.set (i * BitVec.ofNat 64 X0.num.nvars + v).toNat
                          (esN[(i * BitVec.ofNat 64 X0.num.nvars + v).toNat]'hidxEs - minE2)
                        have hlistN : esN1 = esN.set (i.toNat * X0.num.nvars + v.toNat)
                            (esN[i.toNat * X0.num.nvars + v.toNat]'(hesNL.symm ▸ hidxLt) -
                              BitVec.ofNat 32 minE2.toNat) := by
                          dsimp only [esN1]; simp only [hidxBv, hminEq]
                        exact hBack (i + 1#64) _
                          (by rw [hi1]; exact Nat.sub_lt_sub_left hiLtN (Nat.lt_succ_self _))
                          ⟨esN1, by rw [hi1]; exact hiLtN, by rw [hlistN]; exact hlen',
                           by rw [hi1, hlistN]; exact hpref',
                           by rw [hi1, hlistN]; exact hsuff', by fperm hmN1⟩
                      · rw [hNLenNat] at hiGeN
                        have hiEqN : i.toNat = Xv.num.terms.length := Nat.le_antisymm hiLeN hiGeN
                        have hesNEq : esN =
                          mpolyEncodeExps (mpolyShiftCoord Xv.num v.toNat minE2.toNat).terms ++
                            eTailN := by
                          rw [← List.take_append_drop (Xv.num.terms.length * X0.num.nvars) esN,
                            ← hiEqN, hprefN, hsuffN, hiEqN, List.take_length, List.drop_length]
                          rfl
                        -- Now shift den.exps!
                        fwhile_vars (μ := fun i => Xv.den.terms.length - i.toNat)
                          (inv := fun i mD =>
                            ∃ esD : List (BitVec 32),
                              i.toNat ≤ Xv.den.terms.length ∧ esD.length = alD * X0.num.nvars ∧
                              esD.take (i.toNat * X0.num.nvars) =
                                mpolyEncodeExps ((Xv.den.terms.take i.toNat).map fun t =>
                                  ⟨t.coeff, mpolyExpSubCoord t.exp v.toNat minE2.toNat⟩) ∧
                              esD.drop (i.toNat * X0.num.nvars) =
                                mpolyEncodeExps (Xv.den.terms.drop i.toNat) ++ eTailD ∧
                              (cell64 xPtr cN ⋆ cell64 (xPtr + 8#64) eN ⋆
                               cell64 (xPtr + 16#64) (BitVec.ofNat 64 Xv.num.terms.length) ⋆
                               cell64 (xPtr + 24#64) (BitVec.ofNat 64 alN) ⋆
                               cell64 (xPtr + 32#64) (BitVec.ofNat 64 Xv.num.nvars) ⋆
                               array64 cN (hsN ++ cTailN) ⋆ array (t := i32) eN esN ⋆
                               cell64 (xPtr + 40#64) cD ⋆ cell64 (xPtr + 40#64 + 8#64) eD ⋆
                               cell64 (xPtr + 40#64 + 16#64) (BitVec.ofNat 64 Xv.den.terms.length) ⋆
                               cell64 (xPtr + 40#64 + 24#64) (BitVec.ofNat 64 alD) ⋆
                               cell64 (xPtr + 40#64 + 32#64) (BitVec.ofNat 64 Xv.den.nvars) ⋆
                               array64 cD (hsD ++ cTailD) ⋆ array (t := i32) eD esD ⋆
                               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                               BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆ R) mD)
                        · rintro ⟨esD, hiLeD, hesDL, hprefD, hsuffD, hmD⟩
                          have hldLD : loadVal mD i64 (xPtr + 56#64) =
                              some (BitVec.ofNat 64 Xv.den.terms.length) := by
                            rw [← hp56]; exact loadVal_cell64 (by fperm hmD)
                          fsteps_straight; refine wp_ld hldLD ?_
                          fbranch hiLtD hiGeD
                          · rw [hDLenNat] at hiLtD
                            have hnAlD : Xv.den.terms.length ≤ alD :=
                              hlenD ▸ halD ▸ Nat.le_add_right _ _
                            obtain ⟨hi1, hidxBv, hidxLt, _⟩ := qc_exp_idx_info hiLtD hnAlD hltD hvLt
                              hnvNat (hXvDnv ▸ hbytesD)
                            have hidxEs :
                                (i * BitVec.ofNat 64 X0.num.nvars + v).toNat < esD.length := by
                              rw [hidxBv, hesDL]; exact hidxLt
                            have hldED' : loadVal mD i64 (xPtr + 48#64) = some eD := by
                              rw [← hp48]; exact loadVal_cell64 (by fperm hmD)
                            have hldOld :=
                              array32_load_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                              hidxEs (by fperm hmD : (array (t := i32) eD esD ⋆ _) mD)
                            obtain ⟨hstNew,
                                  hmD1⟩ :=
                                    array32_store_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                              (v := esD[(i * BitVec.ofNat 64 X0.num.nvars + v).toNat]'hidxEs -
                                minE2)
                              hidxEs (by fperm hmD : (array (t := i32) eD esD ⋆ _) mD)
                            obtain ⟨_, hlen', hpref', hsuff'⟩ := mpolyEncodeExps_subCoord_step
                              (m := minE2.toNat) hiLtD hvLt (fun t ht => (hlenED t ht).trans hXvDnv)
                              hu32D (hminAllD _ (List.getElem_mem hiLtD)) hesDL hnAlD hprefD hsuffD
                            have hminEq : BitVec.ofNat 32 minE2.toNat = minE2 := by
                              rw [BitVec.ofNat_toNat]; simp
                            fsteps_straight; refine wp_ld hldED' ?_
                            fsteps_straight; refine wp_ld hldED' ?_
                            fsteps_straight; refine wp_ld32 hldOld ?_; fsteps_straight; dsimp only
                            refine wp_st32 hstNew ?_; fsteps_straight
                            let esD1 := esD.set (i * BitVec.ofNat 64 X0.num.nvars + v).toNat
                              (esD[(i * BitVec.ofNat 64 X0.num.nvars + v).toNat]'hidxEs - minE2)
                            have hlistD : esD1 = esD.set (i.toNat * X0.num.nvars + v.toNat)
                                (esD[i.toNat * X0.num.nvars + v.toNat]'(hesDL.symm ▸ hidxLt) -
                                  BitVec.ofNat 32 minE2.toNat) := by
                              dsimp only [esD1]; simp only [hidxBv, hminEq]
                            exact hBack (i + 1#64) _
                              (by rw [hi1]; exact Nat.sub_lt_sub_left hiLtD (Nat.lt_succ_self _))
                              ⟨esD1, by rw [hi1]; exact hiLtD, by rw [hlistD]; exact hlen',
                               by rw [hi1, hlistD]; exact hpref',
                               by rw [hi1, hlistD]; exact hsuff', by fperm hmD1⟩
                          · rw [hDLenNat] at hiGeD
                            have hiEqD : i.toNat = Xv.den.terms.length :=
                              Nat.le_antisymm hiLeD hiGeD
                            have hesDEq : esD =
                              mpolyEncodeExps (mpolyShiftCoord Xv.den v.toNat minE2.toNat).terms ++
                                eTailD := by
                              rw [← List.take_append_drop (Xv.den.terms.length * X0.num.nvars) esD,
                                ← hiEqD, hprefD, hsuffD, hiEqD, List.take_length, List.drop_length]
                              rfl
                            have hpkN :=
                              mpolyQCanon_shift_pack (mem := mD) hXvcan.2.1 hu32N hnvNLt hminAllN
                              hlenN halN hltN hetN hdenN hesNEq hDN (by fperm hmD)
                            have hpkD :=
                              mpolyQCanon_shift_pack (mem := mD) hXvcan.2.2.1 hu32D hnvDLt hminAllD
                              hlenD halD hltD hetD hdenD hesDEq hDD (by fperm hpkN)
                            let Xv' : FmpzMpolyQ := ⟨mpolyShiftCoord Xv.num v.toNat minE2.toNat,
                              mpolyShiftCoord Xv.den v.toNat minE2.toNat⟩
                            have hCan' : mpolyQIsCanonical Xv' := by
                              refine ⟨hXvcan.1, mpolyShiftCoord_isCanonical hXvcan.2.1 hminAllN,
                                mpolyShiftCoord_isCanonical hXvcan.2.2.1 hminAllD,
                                by unfold Xv' mpolyShiftCoord; simpa using hXvcan.2.2.2.1,
                                fun h =>
                                  absurd (by unfold Xv' mpolyShiftCoord at h; simpa using h) hXvne,
                                    ?_⟩
                              unfold Xv' mpolyShiftCoord
                              cases hd : Xv.den.terms with
                              | nil => exact absurd hd hXvcan.2.2.2.1
                              | cons t0 tr =>
                                have hpos := hXvcan.2.2.2.2.2
                                rw [hd] at hpos; exact hpos
                            exact hJsv i mD ⟨rfl, Xv', hXvnv, hCan',
                                  by unfold Xv' mpolyShiftCoord; simpa using hXvne,
                              hShiftStep Xv v.toNat minE2.toNat hXvcan
                                (by rw [hXvnv]; exact hvLt) hminAllN hminAllD hCan' hXveq,
                              fun u hu => by
                                unfold Xv' mpolyShiftCoord at hu; simp only [List.mem_map] at hu
                                rcases hu with ⟨t, ht, rfl⟩; exact hdvdNv t ht,
                              fun u hu => by
                                unfold Xv' mpolyShiftCoord at hu; simp only [List.mem_map] at hu
                                rcases hu with ⟨t, ht, rfl⟩; exact hdvdDv t ht,
                              by fperm hpkD⟩
                        · fsteps_straight
                          exact hJ 0#64 mN ⟨mpolyEncodeExps Xv.den.terms ++ eTailD, Nat.zero_le _,
                            hesDLen, by simp [mpolyEncodeExps], by simp, hmN⟩
                    · fsteps_straight
                      exact hJ 0#64 mv ⟨mpolyEncodeExps Xv.num.terms ++ eTailN, Nat.zero_le _,
                        hesNLen, by simp [mpolyEncodeExps], by simp, by fperm hflD⟩
                  · exact hJsv i mv ⟨rfl, Xv, hXvnv, hXvcan, hXvne, hXveq, hdvdNv, hdvdDv, hmv⟩
              · fsteps_straight
                fsteps_straight; refine wp_ld hldLenD ?_
                fbranch hi2Lt hi2Ge
                · rw [hDLenNat] at hi2Lt
                  fbranch hme2Pos hme2Z
                  · have hnAlD : Xv.den.terms.length ≤ alD := hlenD ▸ halD ▸ Nat.le_add_right _ _
                    have hldEv := hgetRow Xv.den eD alD eTailD _ hXvDnv hlenED hnAlD
                      hesDLen (hXvDnv ▸ hbytesD) (by fperm hflD) i hi2Lt
                    have hevNat := q_canon_phase3_exp_toNat hXvDnv hvLt hlenED hu32D i.toNat hi2Lt
                    have hi21 : (i + 1#64).toNat = i.toNat + 1 :=
                      qc_bv_add1_lt hi2Lt (Nat.lt_of_le_of_lt hnAlD hltD)
                    fsteps_straight; refine wp_ld hldED ?_; fsteps_straight; refine wp_ld32 hldEv ?_
                    fjoin_vars (inv := fun minE2' m2' =>
                      m2' = mv ∧ (∀ t ∈ Xv.num.terms, minE2'.toNat ≤ t.exp.getD v.toNat 0) ∧
                      ∀ j (hj : j < i.toNat + 1),
                        minE2'.toNat ≤
                          (Xv.den.terms[j]'(Nat.lt_of_lt_of_le hj hi2Lt)).exp.getD v.toNat 0)
                    · rintro ⟨hm2Eq, hN', hD'⟩; rcases hm2Eq.symm with rfl; fsteps_straight
                      exact hBack minE2' (i + 1#64) mv
                        (by rw [hi21]; exact Nat.sub_lt_sub_left hi2Lt (Nat.lt_succ_self _))
                        ⟨rfl, hN', by rw [hi21]; exact hi2Lt,
                         fun j hj => hD' j (by rw [hi21] at hj; exact hj)⟩
                    · fbranch hevLt hevGe
                      · exact hJ _ mv ⟨rfl,
                            fun t ht => Nat.le_trans (Nat.le_of_lt hevLt) (hminN2 t ht),
                          fun j hj => by
                            by_cases hjeq : j = i.toNat
                            · subst hjeq; dsimp only [Arg.val]; rw [hevNat]; exact Nat.le_refl _
                            · exact Nat.le_trans (Nat.le_of_lt hevLt)
                                (hminD2 j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq))⟩
                      · exact hJ minE2 mv ⟨rfl, hminN2, fun j hj => by
                          by_cases hjeq : j = i.toNat
                          · subst hjeq; rw [← hevNat]; exact hevGe
                          · exact hminD2 j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq)⟩
                  · have hme0 : minE2.toNat = 0 := Nat.eq_zero_of_le_zero (by simpa using hme2Z)
                    exact hJm2 mv ⟨rfl, fun _ _ => hme0.symm ▸ Nat.zero_le _,
                      fun _ _ => hme0.symm ▸ Nat.zero_le _⟩
                · rw [hDLenNat] at hi2Ge
                  have hi2Eq : i.toNat = Xv.den.terms.length := Nat.le_antisymm hi2Le hi2Ge
                  exact hJm2 mv ⟨rfl, hminN2, fun t ht => by
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                    exact hminD2 j (hi2Eq.symm ▸ hj)⟩
            · fsteps_straight
              exact hJ minE 0#64 mv ⟨rfl, hminNum, Nat.zero_le _, fun _ hj => by simp at hj⟩
          · fsteps_straight
            fsteps_straight; refine wp_ld hldLenN ?_
            fbranch hi1Lt hi1Ge
            · rw [hNLenNat] at hi1Lt
              fbranch hme1Pos hme1Z
              · have hnAlN : Xv.num.terms.length ≤ alN := hlenN ▸ halN ▸ Nat.le_add_right _ _
                have hldEv := hgetRow Xv.num eN alN eTailN _ hXvnv hlenEN hnAlN
                  hesNLen (hXvnv ▸ hbytesN) (by fperm hflD) i hi1Lt
                have hevNat := q_canon_phase3_exp_toNat hXvnv hvLt hlenEN hu32N i.toNat hi1Lt
                have hi11 : (i + 1#64).toNat = i.toNat + 1 :=
                  qc_bv_add1_lt hi1Lt (Nat.lt_of_le_of_lt hnAlN hltN)
                fsteps_straight; refine wp_ld hldEN ?_; fsteps_straight; refine wp_ld32 hldEv ?_
                fjoin_vars (inv := fun minE' m1' =>
                  m1' = mv ∧ ∀ j (hj : j < i.toNat + 1),
                    minE'.toNat ≤
                      (Xv.num.terms[j]'(Nat.lt_of_lt_of_le hj hi1Lt)).exp.getD v.toNat 0)
                · rintro ⟨hm1Eq, hN'⟩; rcases hm1Eq.symm with rfl; fsteps_straight
                  exact hBack minE' (i + 1#64) mv
                    (by rw [hi11]; exact Nat.sub_lt_sub_left hi1Lt (Nat.lt_succ_self _))
                    ⟨rfl, by rw [hi11]; exact Nat.le_add_left 1 _, by rw [hi11]; exact hi1Lt,
                     fun j hj => hN' j (by rw [hi11] at hj; exact hj)⟩
                · fbranch hevLt hevGe
                  · exact hJ _ mv ⟨rfl, fun j hj => by
                      by_cases hjeq : j = i.toNat
                      · subst hjeq; dsimp only [Arg.val]; rw [hevNat]; exact Nat.le_refl _
                      · exact Nat.le_trans (Nat.le_of_lt hevLt)
                          (hminInv j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq))⟩
                  · exact hJ minE mv ⟨rfl, fun j hj => by
                      by_cases hjeq : j = i.toNat
                      · subst hjeq; rw [← hevNat]; exact hevGe
                      · exact hminInv j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq)⟩
              · have hme0 : minE.toNat = 0 := Nat.eq_zero_of_le_zero (by simpa using hme1Z)
                exact hJm1 mv ⟨rfl, fun _ _ => hme0.symm ▸ Nat.zero_le _⟩
            · rw [hNLenNat] at hi1Ge
              have hi1Eq : i.toNat = Xv.num.terms.length := Nat.le_antisymm hiLe hi1Ge
              exact hJm1 mv ⟨rfl, fun t ht => by
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                exact hminInv j (hi1Eq.symm ▸ hj)⟩
        · fsteps_straight
          exact hJ (BitVec.ofNat 32 ((Xv.num.terms[0]'hNPos).exp.getD v.toNat 0)) 1#64 mv
            ⟨rfl, by decide, hNPos, fun j hj => by
              have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by simpa using hj))
              subst this; rw [hmin0Nat]; exact Nat.le_refl _⟩
      · exact hJsh mv ⟨Xv, hXvnv, hXvcan, hXvne, hXveq, hdvdNv, hdvdDv, hmv⟩
    · fsteps_straight
      exact hJ 0#64 m5 ⟨X2, Nat.zero_le _, hX2nv, hX2can, hX2ne, hX2eq, hdvdN2, hdvdD2, hm5⟩
  · exact hJsh m5 ⟨X2, hX2nv, hX2can, hX2ne, hX2eq, hdvdN2, hdvdD2, hm5⟩

theorem q_canon_phase3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx pool arena xPtr : Val i64} {Jsh : Cont []}
    {st5 : PoolState} {ar : ArenaState} {X0 X2 : FmpzMpolyQ}
    {rnVal rdVal : Int} {alN alD : Nat} {dN dD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hX0nv : X0.num.nvars = X0.den.nvars) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den)
    (hX2nv : X2.num.nvars = X0.num.nvars) (hX2can : mpolyQIsCanonical X2)
    (hX2ne : X2.num.terms ≠ []) (hX2eq : mpolyQEquiv X2 X0)
    (hdvdN2 : ∀ t ∈ X2.num.terms, rnVal ∣ t.coeff)
    (hdvdD2 : ∀ t ∈ X2.den.terms, rdVal ∣ t.coeff)
    (hm5 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
          FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolyAtCap st5 xPtr X2.num alN) dN ⋆
      WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X2.den alD) dD ⋆ R) m5)
    (hJsh : ∀ m6,
      (∃ X3 : FmpzMpolyQ,
        X3.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical X3 ∧ X3.num.terms ≠ [] ∧
        mpolyQEquiv X3 X0 ∧
        (∀ t ∈ X3.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ X3.den.terms, rdVal ∣ t.coeff) ∧
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆
         WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆ R) m6) → Jsh () m6) :
    wp Γ Q X (qcPhase3Expr xPtr (BitVec.ofNat 64 X0.num.nvars) Jsh) m5 :=
  q_canon_phase3_wp_rel mpolyQEquiv hX0nv hnvLt hX2nv hX2can hX2ne hX2eq
    (fun _ _ _ hXvcan hvLt hminN hminD hCan' hXveq =>
      mpolyQCanon_equiv_step hXvcan hCan' hX0NL hX0DL hX0nv
        (mpolyQEquiv_shiftCoord hXvcan.2.1 hXvcan.2.2.1 hXvcan.1 hvLt hminN hminD) hXveq)
    hdvdN2 hdvdD2 hm5 hJsh

end

end LeanQbe.T.Examples.Flint.Proofs
